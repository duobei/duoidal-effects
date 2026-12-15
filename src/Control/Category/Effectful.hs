-- | Effectful multicategories (Chapter 4.2 of arXiv:2504.10314).
--
-- An effectful multicategory is a triple @(C0, C1, J)@ where @C0@ is a
-- 'Multicategory' (pure morphisms), @C1@ is a 'Premulticategory' (effectful
-- morphisms), and @J : C0 -> C1@ is an identity-on-objects premulticategory
-- morphism preserving centrality (Definition 4.1, Ch. 4.2).
module Control.Category.Effectful
  ( EffectfulMulticategory (..)
  , pmSubstAllPure
  , pmSubstAllPureAt
  ) where

import Control.Category.Multicategory
import Control.Category.Premulticategory
import Control.Category.Duoidal.Context
import Data.Type.Equality ((:~:) (..))

-- | An effectful multicategory @(c0, c1, embedPure)@ (Definition 4.1, Ch. 4.2).
class (Multicategory c0, Premulticategory c1) => EffectfulMulticategory c0 c1 | c1 -> c0 where
  -- | Centrality-preserving inclusion @J : C0(Gamma; B) -> C1(Gamma; B)@.
  embedPure :: c0 xs b -> c1 xs b

instance EffectfulMulticategory PureFn PureFn where
  embedPure = id

instance EffectfulMulticategory PureFn (StatefulFn s) where
  embedPure (PureFn f) = StatefulFn $ \xs s -> (f xs, s)

instance Monoid w => EffectfulMulticategory PureFn (TraceFn w) where
  embedPure (PureFn f) = TraceFn $ \xs -> (f xs, mempty)

instance EffectfulMulticategory PureFn (ExceptFn e) where
  embedPure (PureFn f) = ExceptFn (Right . f)

-- | Simultaneous substitution of a collection of /pure/ morphisms into an
-- effectful term (Equation 4.1.4), well-defined regardless of order because
-- every @embedPure u_i@ is central in @c1@.
pmSubstAllPure
  :: EffectfulMulticategory c0 c1
  => c1 (Targets ps) b
  -> AllPure c0 ps
  -> c1 (FlatInputs ps) b
pmSubstAllPure = pmSubstAllPureAt SNil

-- | Prefix-generalized version of 'pmSubstAllPure' starting after @SList pre@.
pmSubstAllPureAt
  :: forall c0 c1 pre rest b
   . EffectfulMulticategory c0 c1
  => SList pre
  -> c1 (pre ++ Targets rest) b
  -> AllPure c0 rest
  -> c1 (pre ++ FlatInputs rest) b
pmSubstAllPureAt sPre acc APNil =
  case appendNilRight sPre of
    Refl -> acc
pmSubstAllPureAt sPre acc (APCons sDelta u rest) =
  let sPost = targetsOfPure rest
   in case (appendAssoc sPre sDelta sPost, appendAssoc sPre sDelta (effInputContext rest)) of
        (Refl, Refl) ->
          let acc' = pmSubst sPre sDelta sPost acc (embedPure u)
           in pmSubstAllPureAt (pureContextPrefix sPre sDelta) acc' rest
