{-# LANGUAGE UndecidableInstances #-}

-- | Duoidally enriched multicategories @([->, Set], x, [])-Mult@ and the
-- bidirectional equivalence with effectful multicategories (Chapter 6 of
-- arXiv:2504.10314, Lemma 6.7 & Section 6.2).
--
-- A @([->, Set], x, [])@-multicategory supplies:
--
--   * pure simultaneous substitution 'psub', and
--   * effectful substitution 'esub' where /at most one/ argument is effectful
--     (enforced statically via 'OneEffectful', including nullary 'EffNil').
module Control.Category.Enriched.Duoidal
  ( DuoidalMulticategory (..)
  , dId
  , psub
  , esubBinaryFunny
    -- * Bidirectional equivalence (Section 6.2)
  , esubFromEffectful
  , substFromDuoidal
  , IdSlots
  ) where

import Control.Category.Duoidal.Arrow (ArrowObj (..), Funny1 (..))
import Control.Category.Duoidal.Context
import Control.Category.Effectful
import Control.Category.Effectful.Free (FreeEff, FreePure)
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Data.Type.Equality ((:~:) (..))

-- | A multicategory enriched in the duoidal category @([->, Set], x, [])@
-- (Definition 6.4 & Lemma 6.7, Ch. 6).
class Multicategory c0 => DuoidalMulticategory c0 c1 | c1 -> c0 where
  -- | Hom-object in @[->, Set]@: @C(Gamma; B)_0 -> C(Gamma; B)_1@.
  homArrow :: ArrowObj (c0 xs b) (c1 xs b)

  -- | Effectful substitution @esub_j@ with at most one effectful slot (Lemma 6.7).
  esub :: c1 (Targets ps) b -> OneEffectful c0 c1 ps -> c1 (FlatInputs ps) b

-- | Pure identity morphism @id_A in C(A; A)_0@ (Lemma 6.7).
dId :: Multicategory c0 => c0 '[a] a
dId = mcId

-- | Pure simultaneous substitution @psub@ (Lemma 6.7).
psub :: Multicategory c0 => c0 (Targets ps) b -> AllPure c0 ps -> c0 (FlatInputs ps) b
psub = mcComp

-- | Direct bridge from Chapter 5's funny tensor 'Funny1' to Chapter 6's binary
-- effectful substitution 'esub': a binary morphism @t : [a1, a2] -> b@ takes
-- a pair of arguments in @C(d1; a1) [] C(d2; a2)@ where at most one side is
-- effectful.
esubBinaryFunny
  :: DuoidalMulticategory c0 c1
  => SList d1
  -> SList d2
  -> c1 '[a1, a2] b
  -> Funny1 (c0 d1 a1) (c1 d1 a1) (c0 d2 a2) (c1 d2 a2)
  -> c1 (d1 ++ (d2 ++ '[])) b
esubBinaryFunny sd1 sd2 t = \case
  LeftPure u1 u2 -> esub t (EffThere sd1 u1 (EffHere sd2 u2 APNil))
  RightPure u1 u2 -> esub t (EffHere sd1 u1 (APCons sd2 u2 APNil))

-- | Direction 1 (Section 6.2.3): Every 'EffectfulMulticategory' yields a
-- 'DuoidalMulticategory' by defining @esub_j@ via unary 'pmSubst' (pure
-- arguments commute with everything by centrality).
esubFromEffectful
  :: forall c0 c1 ps b
   . EffectfulMulticategory c0 c1
  => c1 (Targets ps) b
  -> OneEffectful c0 c1 ps
  -> c1 (FlatInputs ps) b
esubFromEffectful t args = go SNil t args
  where
    go
      :: forall pre rest
       . SList pre
      -> c1 (pre ++ Targets rest) b
      -> OneEffectful c0 c1 rest
      -> c1 (pre ++ FlatInputs rest) b
    go sPre acc EffNil =
      case appendNilRight sPre of
        Refl -> acc
    go sPre acc (EffHere sDelta effArg pureRest) =
      let sPost = targetsOfPure pureRest
       in case (appendAssoc sPre sDelta sPost, appendAssoc sPre sDelta (effInputContext pureRest)) of
            (Refl, Refl) ->
              let afterEff = pmSubst sPre sDelta sPost acc effArg
               in pmSubstAllPureAt (pureContextPrefix sPre sDelta) afterEff pureRest
    go sPre acc (EffThere sDelta pureArg effRest) =
      let sPost = targetsOfOne effRest
       in case (appendAssoc sPre sDelta sPost, appendAssoc sPre sDelta (flatOfOne effRest)) of
            (Refl, Refl) ->
              let afterPure = pmSubst sPre sDelta sPost acc (embedPure pureArg)
               in go (pureContextPrefix sPre sDelta) afterPure effRest

-- | Type-level padding of a context @[A1, ..., Ak]@ with identity slots
-- @'[ '([A1], A1), ..., '([Ak], Ak) ]@.
type family IdSlots (xs :: [k]) :: [([k], k)] where
  IdSlots '[] = '[]
  IdSlots (x ': xs) = '( '[x], x) ': IdSlots xs

-- | Direction 2 (Section 6.2.2): Every 'DuoidalMulticategory' yields unary
-- substitution @t[Gamma, u, Gamma']@ by padding all other slots with 'dId'.
substFromDuoidal
  :: forall c0 c1 pre delta post a b
   . DuoidalMulticategory c0 c1
  => SList pre
  -> SList delta
  -> SList post
  -> c1 (pre ++ (a ': post)) b
  -> c1 delta a
  -> c1 (pre ++ (delta ++ post)) b
substFromDuoidal sPre sDelta sPost t u =
  let postPad :: AllPure c0 (IdSlots post)
      postPad = mkIdPure sPost
      oneEff :: OneEffectful c0 c1 (IdSlots pre ++ ('(delta, a) ': IdSlots post))
      oneEff = mkOneEff sPre (EffHere sDelta u postPad)
   in case (targetsIdPad sPre sPost, flatIdPad sPre sDelta sPost) of
        (Refl, Refl) -> esub t oneEff
  where
    mkIdPure :: forall xs. SList xs -> AllPure c0 (IdSlots xs)
    mkIdPure SNil = APNil
    mkIdPure (SCons s) = APCons (SCons SNil) dId (mkIdPure s)

    mkOneEff
      :: forall xs rest
       . SList xs
      -> OneEffectful c0 c1 rest
      -> OneEffectful c0 c1 (IdSlots xs ++ rest)
    mkOneEff SNil e = e
    mkOneEff (SCons s) e = EffThere (SCons SNil) dId (mkOneEff s e)

    targetsIdPad
      :: forall xs ys
       . SList xs
      -> SList ys
      -> Targets (IdSlots xs ++ ('(delta, a) ': IdSlots ys)) :~: (xs ++ (a ': ys))
    targetsIdPad SNil ys =
      case targetsIdOnly ys of
        Refl -> Refl
    targetsIdPad (SCons s) ys =
      case targetsIdPad s ys of
        Refl -> Refl

    targetsIdOnly :: forall ys. SList ys -> Targets (IdSlots ys) :~: ys
    targetsIdOnly SNil = Refl
    targetsIdOnly (SCons s) =
      case targetsIdOnly s of
        Refl -> Refl

    flatIdPad
      :: forall xs ys
       . SList xs
      -> SList delta
      -> SList ys
      -> FlatInputs (IdSlots xs ++ ('(delta, a) ': IdSlots ys)) :~: (xs ++ (delta ++ ys))
    flatIdPad SNil _ ys =
      case flatIdOnly ys of
        Refl -> Refl
    flatIdPad (SCons s) sd ys =
      case flatIdPad s sd ys of
        Refl -> Refl

    flatIdOnly :: forall ys. SList ys -> FlatInputs (IdSlots ys) :~: ys
    flatIdOnly SNil = Refl
    flatIdOnly (SCons s) =
      case flatIdOnly s of
        Refl -> Refl

-- Concrete DuoidalMulticategory instances derived directly from EffectfulMulticategory.

instance DuoidalMulticategory PureFn PureFn where
  homArrow = ArrowObj embedPure
  esub = esubFromEffectful

instance DuoidalMulticategory PureFn (StatefulFn s) where
  homArrow = ArrowObj embedPure
  esub = esubFromEffectful

instance Monoid w => DuoidalMulticategory PureFn (TraceFn w) where
  homArrow = ArrowObj embedPure
  esub = esubFromEffectful

instance DuoidalMulticategory PureFn (ExceptFn e) where
  homArrow = ArrowObj embedPure
  esub = esubFromEffectful

instance DuoidalMulticategory (FreePure p) (FreeEff p e) where
  homArrow = ArrowObj embedPure
  esub = esubFromEffectful

targetsOfOne :: OneEffectful p e ps -> SList (Targets ps)
targetsOfOne EffNil = SNil
targetsOfOne (EffHere _ _ rest) = SCons (targetsOfPure rest)
targetsOfOne (EffThere _ _ rest) = SCons (targetsOfOne rest)

flatOfOne :: OneEffectful p e ps -> SList (FlatInputs ps)
flatOfOne EffNil = SNil
flatOfOne (EffHere sd _ rest) = pureContextPrefix sd (effInputContext rest)
flatOfOne (EffThere sd _ rest) = pureContextPrefix sd (flatOfOne rest)
