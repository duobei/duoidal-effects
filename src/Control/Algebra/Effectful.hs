{-# LANGUAGE UndecidableInstances #-}

-- | 2-morphisms (transformations) and Effectful Algebras (Chapter 6.3 of
-- arXiv:2504.10314, Definitions 6.1–6.3 & Proposition 6.2).
--
-- An algebra for an effectful multicategory @C@ in a target effectful
-- multicategory @D@ is a morphism @F : C -> D@ mapping source sorts via
-- defunctionalized type family 'Apply'; a morphism of algebras is a 2-morphism
-- @eta : F => G@ indexed by a sort witness @s a@, with /pure/ unary components
-- @eta_A in D(F A; G A)_0@ satisfying the naturality square (Definition 6.1).
module Control.Algebra.Effectful
  ( -- * Defunctionalized object mappings for non-identity algebras
    Apply
  , MapCtx
  , IdTag
    -- * Morphisms of effectful multicategories (Algebras)
  , EffectfulMorphism (..)
    -- * 2-morphisms / Algebra homomorphisms (Definition 6.1 & Proposition 6.2)
  , Transformation (..)
  , idTrans
  , compTrans
    -- * Definition 6.1 naturality square helpers
  , SortsWitness (..)
  , naturalityPurePair
  , naturalityEffPair
  ) where

import Control.Category.Duoidal.Context
import Control.Category.Effectful
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Data.Kind (Type)
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (..))

-- | Defunctionalized object-level mapping @F(a)@ for multicategory morphisms.
type family Apply (f :: Type) (a :: j) :: k

-- | Lift an object-level mapping @f@ across a context @[A1, ..., An]@.
type family MapCtx (f :: Type) (xs :: [j]) :: [k] where
  MapCtx _ '[] = '[]
  MapCtx f (x ': xs) = Apply f x ': MapCtx f xs

-- | Tag for the identity object mapping @Apply IdTag a = a@.
data IdTag
type instance Apply IdTag a = a

-- | A morphism @(f0, f1) : (C0, C1) -> (D0, D1)@ of effectful / duoidally
-- enriched multicategories with object map @f@ (Definition 4.5 & Lemma 6.8).
data EffectfulMorphism f (c0 :: [j] -> j -> Type) (c1 :: [j] -> j -> Type) d0 d1 = EffectfulMorphism
  { mapPure :: forall xs b. c0 xs b -> d0 (MapCtx f xs) (Apply f b)
  , mapEff :: forall xs b. c1 xs b -> d1 (MapCtx f xs) (Apply f b)
  }

-- | A 2-morphism (transformation) @eta : f => g@ between two algebras
-- @f, g : C -> D@ over source sorts witnessed by @s :: j -> Type@ (Definition 6.1).
--
-- Indexing by @s a@ preserves source/target algebra tags @f, g@ in the type
-- system and avoids the parametricity collapse of unconstrained
-- @forall a. d0 '[a] a@, allowing genuine non-trivial homomorphisms (such as
-- @length :: [()] -> Int@ between list-carrier and integer-carrier algebras).
newtype Transformation (s :: j -> Type) d0 (f :: Type) (g :: Type) = Transformation
  { component :: forall (a :: j). s a -> d0 '[Apply f a] (Apply g a)
  }

-- | Identity 2-morphism @id_f : f => f@ (Proposition 6.2).
idTrans :: Multicategory d0 => Transformation s d0 f f
idTrans = Transformation (const mcId)

-- | Vertical composition @eps * eta : f => h@ of 2-morphisms (Proposition 6.2).
compTrans
  :: Multicategory d0
  => Transformation s d0 g h
  -> Transformation s d0 f g
  -> Transformation s d0 f h
compTrans (Transformation eps) (Transformation eta) =
  Transformation $ \sa ->
    mcComp (eps sa) (APCons (SCons SNil) (eta sa) APNil)

-- | Witness for a list of source sorts @[A1, ..., An]@, enabling generic
-- construction of Definition 6.1 naturality squares for arbitrary arity @n@.
data SortsWitness (s :: j -> Type) (xs :: [j]) where
  SWNil :: SortsWitness s '[]
  SWCons :: s x -> SortsWitness s xs -> SortsWitness s (x ': xs)

type family TransSlots (f :: Type) (g :: Type) (xs :: [j]) :: [([Type], Type)] where
  TransSlots _ _ '[] = '[]
  TransSlots f g (x ': xs) = '( '[Apply f x], Apply g x) ': TransSlots f g xs

transAllPure
  :: Transformation s d0 f g
  -> SortsWitness s xs
  -> AllPure d0 (TransSlots f g xs)
transAllPure _ SWNil = APNil
transAllPure eta (SWCons sx rest) =
  APCons (SCons SNil) (component eta sx) (transAllPure eta rest)

targetsTransSlots
  :: Proxy f
  -> Proxy g
  -> SortsWitness s xs
  -> Targets (TransSlots f g xs) :~: MapCtx g xs
targetsTransSlots _ _ SWNil = Refl
targetsTransSlots pf pg (SWCons _ rest) =
  case targetsTransSlots pf pg rest of
    Refl -> Refl

flatTransSlots
  :: Proxy f
  -> Proxy g
  -> SortsWitness s xs
  -> FlatInputs (TransSlots f g xs) :~: MapCtx f xs
flatTransSlots _ _ SWNil = Refl
flatTransSlots pf pg (SWCons _ rest) =
  case flatTransSlots pf pg rest of
    Refl -> Refl

sortsSpine :: Proxy f -> SortsWitness s xs -> SList (MapCtx f xs :: [Type])
sortsSpine _ SWNil = SNil
sortsSpine pf (SWCons _ rest) = SCons (sortsSpine pf rest)

-- | Construct the two paths @(lhs, rhs)@ of the Definition 6.1 naturality
-- square for a /pure/ n-ary operation @fOp@ / @gOp@:
--
--   * @lhs = eta_B (fOp)@
--   * @rhs = gOp (eta_{A1}, ..., eta_{An})@
naturalityPurePair
  :: forall s d0 f g xs b
   . Multicategory d0
  => SortsWitness s xs
  -> s b
  -> Transformation s d0 f g
  -> d0 (MapCtx f xs) (Apply f b)
  -> d0 (MapCtx g xs) (Apply g b)
  -> (d0 (MapCtx f xs) (Apply g b), d0 (MapCtx f xs) (Apply g b))
naturalityPurePair sw sb eta fOp gOp =
  let pf = Proxy @f
      pg = Proxy @g
      sf = sortsSpine pf sw
      lhs =
        case appendNilRight sf of
          Refl -> mcComp (component eta sb) (APCons sf fOp APNil)
      rhs =
        case (targetsTransSlots pf pg sw, flatTransSlots pf pg sw) of
          (Refl, Refl) -> mcComp gOp (transAllPure eta sw)
   in (lhs, rhs)

-- | Construct the two paths @(lhs, rhs)@ of the Definition 6.1 naturality
-- square for an /effectful/ n-ary operation @fOp@ / @gOp@:
--
--   * @lhs = J(eta_B) [fOp]@
--   * @rhs = gOp [J(eta_{A1}), ..., J(eta_{An})]@
naturalityEffPair
  :: forall s d0 d1 f g xs b
   . EffectfulMulticategory d0 d1
  => SortsWitness s xs
  -> s b
  -> Transformation s d0 f g
  -> d1 (MapCtx f xs) (Apply f b)
  -> d1 (MapCtx g xs) (Apply g b)
  -> (d1 (MapCtx f xs) (Apply g b), d1 (MapCtx f xs) (Apply g b))
naturalityEffPair sw sb eta fOp gOp =
  let pf = Proxy @f
      pg = Proxy @g
      sf = sortsSpine pf sw
      lhs =
        case appendNilRight sf of
          Refl -> pmSubst SNil sf SNil (embedPure (component eta sb)) fOp
      rhs =
        case (targetsTransSlots pf pg sw, flatTransSlots pf pg sw) of
          (Refl, Refl) -> pmSubstAllPure gOp (transAllPure eta sw)
   in (lhs, rhs)
