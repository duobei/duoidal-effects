{-# LANGUAGE UndecidableInstances #-}

-- | Type-level context manipulation for multi-ary categorical structures.
--
-- Models contexts @Gamma = [A1, ..., An]@ as promoted type lists with
-- singleton witnesses ('SList') so unary slot substitution @t[Gamma, u, Gamma']@
-- and simultaneous substitution @t(u1, ..., un)@ are statically type-safe.
module Control.Category.Duoidal.Context
  ( -- * Type-level list operations
    type (++)
  , Targets
  , FlatInputs
    -- * Heterogeneous value lists
  , HList (..)
  , hAppend
  , hSplit
  , hSplit3
  , hHead
    -- * Singleton context witnesses
  , SList (..)
  , KnownContext (..)
    -- * Argument collections for simultaneous and single-effectful substitution
  , AllPure (..)
  , OneEffectful (..)
  , embedAllPure
  , pureContextPrefix
  , effInputContext
  , targetsOfPure
  , appendNilRight
  , appendAssoc
  ) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

infixr 5 ++

-- | Type-level list concatenation.
type family (xs :: [k]) ++ (ys :: [k]) :: [k] where
  '[] ++ ys = ys
  (x ': xs) ++ ys = x ': (xs ++ ys)

-- | Extract target types @[A1, ..., An]@ from a list of @(Delta_i, A_i)@ pairs.
type family Targets (ps :: [([k], k)]) :: [k] where
  Targets '[] = '[]
  Targets ('(_, a) ': rest) = a ': Targets rest

-- | Flatten input contexts @Delta_1 ++ ... ++ Delta_n@ from @(Delta_i, A_i)@ pairs.
type family FlatInputs (ps :: [([k], k)]) :: [k] where
  FlatInputs '[] = '[]
  FlatInputs ('(d, _) ': rest) = d ++ FlatInputs rest

-- | Heterogeneous list representing an assignment of values to a context @Gamma@.
data HList (xs :: [Type]) where
  HNil :: HList '[]
  HCons :: x -> HList xs -> HList (x ': xs)

infixr 5 `HCons`

instance Eq (HList '[]) where
  HNil == HNil = True

instance (Eq x, Eq (HList xs)) => Eq (HList (x ': xs)) where
  HCons a as == HCons b bs = a == b && as == bs

instance Show (HList '[]) where
  show HNil = "[]"

instance (Show x, Show (HList xs)) => Show (HList (x ': xs)) where
  show (HCons a as) = show a <> " : " <> show as

-- | Concatenate two heterogeneous lists.
hAppend :: HList xs -> HList ys -> HList (xs ++ ys)
hAppend HNil ys = ys
hAppend (HCons x xs) ys = HCons x (hAppend xs ys)

-- | Extract the single value from a unary context.
hHead :: HList '[a] -> a
hHead (HCons x HNil) = x

-- | Singleton spine witness for a type-level context.
data SList (xs :: [k]) where
  SNil :: SList '[]
  SCons :: SList xs -> SList (x ': xs)

-- | Class for implicitly synthesizing context spine witnesses.
class KnownContext (xs :: [k]) where
  sList :: SList xs

instance KnownContext '[] where
  sList = SNil

instance KnownContext xs => KnownContext (x ': xs) where
  sList = SCons sList

-- | Split @HList (xs ++ ys)@ using the spine witness of @xs@.
hSplit :: forall xs ys. SList xs -> HList (xs ++ ys) -> (HList xs, HList ys)
hSplit SNil ys = (HNil, ys)
hSplit (SCons s) (HCons x rest) =
  let (xs, ys) = hSplit s rest
   in (HCons x xs, ys)

-- | Split @HList (pre ++ (delta ++ post))@ into three slices guided by
-- @SList pre@, @SList delta@, and @SList post@.
hSplit3
  :: SList pre
  -> SList delta
  -> SList post
  -> HList (pre ++ (delta ++ post))
  -> (HList pre, HList delta, HList post)
hSplit3 sPre sDelta _ xs =
  let (xPre, rest1) = hSplit sPre xs
      (xDelta, xPost) = hSplit sDelta rest1
   in (xPre, xDelta, xPost)

-- | A collection of pure morphisms @u_i : Delta_i -> A_i@ for simultaneous substitution.
data AllPure (p :: [Type] -> Type -> Type) (ps :: [([Type], Type)]) where
  APNil :: AllPure p '[]
  APCons
    :: SList d
    -> p d a
    -> AllPure p rest
    -> AllPure p ('(d, a) ': rest)

-- | A collection of morphisms where /at most one/ slot is effectful:
--
--   * 'EffNil' covers nullary substitution (@n = 0@, corresponding to the
--     duoidal unit @J = id_1 : 1 -> 1@).
--   * For @n >= 1@, 'EffHere' / 'EffThere' place one slot in @effHom@ and all
--     other slots in @pureHom@. (Zero effectful arguments for @n >= 1@ are
--     represented by promoting any single pure argument via @embedPure@, which
--     is independent of the chosen slot by the pushout coherence law Lemma 6.7 (1b).)
data OneEffectful
  (pureHom :: [Type] -> Type -> Type)
  (effHom :: [Type] -> Type -> Type)
  (ps :: [([Type], Type)])
  where
  EffNil :: OneEffectful pureHom effHom '[]
  EffHere
    :: SList d
    -> effHom d a
    -> AllPure pureHom rest
    -> OneEffectful pureHom effHom ('(d, a) ': rest)
  EffThere
    :: SList d
    -> pureHom d a
    -> OneEffectful pureHom effHom rest
    -> OneEffectful pureHom effHom ('(d, a) ': rest)

-- | Embed an 'AllPure' collection into 'OneEffectful' by promoting slot @j@
-- (0-indexed) via @embed@. For @APNil@, returns @Just EffNil@.
embedAllPure
  :: (forall d a. pureHom d a -> effHom d a)
  -> Int
  -> AllPure pureHom ps
  -> Maybe (OneEffectful pureHom effHom ps)
embedAllPure _ 0 APNil = Just EffNil
embedAllPure _ _ APNil = Nothing
embedAllPure emb 0 (APCons sd u rest) = Just (EffHere sd (emb u) rest)
embedAllPure emb j (APCons sd u rest)
  | j > 0 = EffThere sd u <$> embedAllPure emb (j - 1) rest
  | otherwise = Nothing

-- | Witness of the prefix context before the effectful slot.
pureContextPrefix :: SList xs -> SList ys -> SList (xs ++ ys)
pureContextPrefix SNil ys = ys
pureContextPrefix (SCons xs) ys = SCons (pureContextPrefix xs ys)

-- | Spine witness for the flattened inputs of a pure collection.
effInputContext :: AllPure p ps -> SList (FlatInputs ps)
effInputContext APNil = SNil
effInputContext (APCons sd _ rest) = pureContextPrefix sd (effInputContext rest)

-- | Spine witness for the target types of a pure collection.
targetsOfPure :: AllPure p ps -> SList (Targets ps)
targetsOfPure APNil = SNil
targetsOfPure (APCons _ _ rest) = SCons (targetsOfPure rest)

-- | Right identity of type-level list concatenation.
appendNilRight :: SList xs -> (xs ++ '[]) :~: xs
appendNilRight SNil = Refl
appendNilRight (SCons s) =
  case appendNilRight s of
    Refl -> Refl

-- | Associativity of type-level list concatenation.
appendAssoc :: SList xs -> SList ys -> SList zs -> ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))
appendAssoc SNil _ _ = Refl
appendAssoc (SCons s) ys zs =
  case appendAssoc s ys zs of
    Refl -> Refl
