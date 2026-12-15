-- | Premulticategories (Chapter 4.1 of arXiv:2504.10314, Staton & Levy).
--
-- Unlike a 'Control.Category.Multicategory.Multicategory', a premulticategory
-- only provides /unary slot substitution/ @t[Gamma, u, Gamma']@ and does /not/
-- assume that substituting two arbitrary morphisms into distinct slots commutes.
module Control.Category.Premulticategory
  ( Premulticategory (..)
    -- * Concrete models
  , StatefulFn (..)
  , TraceFn (..)
  , ExceptFn (..)
    -- * Smart constructors
  , statefulUnary
  , statefulBinary
  , traceUnary
  , traceBinary
  , exceptUnary
  , exceptBinary
  ) where

import Control.Category.Multicategory (PureFn (..))
import Control.Category.Duoidal.Context
import Data.Kind (Type)

-- | A premulticategory (Definition 4.1, Ch. 4.1).
class Premulticategory (p :: [Type] -> Type -> Type) where
  -- | Identity morphism @id_A : [A] -> A@.
  pmId :: p '[a] a

  -- | Unary substitution @t[Gamma, u, Gamma']@ at the slot after prefix @Gamma@
  -- and before suffix @Gamma'@.
  --
  -- Evaluation order: @u@ runs /first/ on @Delta@, producing @a@ and any side
  -- effects, then @t@ runs on @Gamma, a, Gamma'@.
  pmSubst
    :: SList pre
    -> SList delta
    -> SList post
    -> p (pre ++ (a ': post)) b
    -> p delta a
    -> p (pre ++ (delta ++ post)) b

-- | Every pure multicategory is a premulticategory (all morphisms are central).
instance Premulticategory PureFn where
  pmId = PureFn hHead
  pmSubst sPre sDelta sPost (PureFn t) (PureFn u) = PureFn $ \xs ->
    let (xPre, xDelta, xPost) = hSplit3 sPre sDelta sPost xs
        a = u xDelta
     in t (hAppend xPre (HCons a xPost))

-- | The premulticategory of stateful functions @C_S@ (Example 4.7, Ch. 4.1):
-- @C_S(A1, ..., An; B) = (A1 x ... x An) x S -> B x S@.
newtype StatefulFn (s :: Type) (xs :: [Type]) (b :: Type) = StatefulFn
  { runStatefulFn :: HList xs -> s -> (b, s)
  }

instance Premulticategory (StatefulFn s) where
  pmId = StatefulFn $ \xs s -> (hHead xs, s)
  pmSubst sPre sDelta sPost (StatefulFn t) (StatefulFn u) = StatefulFn $ \xs s0 ->
    let (xPre, xDelta, xPost) = hSplit3 sPre sDelta sPost xs
        (a, s1) = u xDelta s0
     in t (hAppend xPre (HCons a xPost)) s1

-- | Premulticategory of writer/trace functions over a (typically non-commutative)
-- monoid @w@, making evaluation order directly observable in the log.
newtype TraceFn (w :: Type) (xs :: [Type]) (b :: Type) = TraceFn
  { runTraceFn :: HList xs -> (b, w)
  }

instance Monoid w => Premulticategory (TraceFn w) where
  pmId = TraceFn $ \xs -> (hHead xs, mempty)
  pmSubst sPre sDelta sPost (TraceFn t) (TraceFn u) = TraceFn $ \xs ->
    let (xPre, xDelta, xPost) = hSplit3 sPre sDelta sPost xs
        (a, w1) = u xDelta
        (b, w2) = t (hAppend xPre (HCons a xPost))
     in (b, w1 <> w2)

-- | Premulticategory of fallible computations @Either e b@, where two failing
-- arguments do not commute because the first failure short-circuits.
newtype ExceptFn (e :: Type) (xs :: [Type]) (b :: Type) = ExceptFn
  { runExceptFn :: HList xs -> Either e b
  }

instance Premulticategory (ExceptFn e) where
  pmId = ExceptFn (Right . hHead)
  pmSubst sPre sDelta sPost (ExceptFn t) (ExceptFn u) = ExceptFn $ \xs ->
    let (xPre, xDelta, xPost) = hSplit3 sPre sDelta sPost xs
     in case u xDelta of
          Left err -> Left err
          Right a -> t (hAppend xPre (HCons a xPost))

-- | Lift a unary stateful function into 'StatefulFn'.
statefulUnary :: (a -> s -> (b, s)) -> StatefulFn s '[a] b
statefulUnary f = StatefulFn (f . hHead)

-- | Lift a binary stateful function into 'StatefulFn'.
statefulBinary :: (a -> b -> s -> (c, s)) -> StatefulFn s '[a, b] c
statefulBinary f = StatefulFn $ \(HCons a (HCons b HNil)) -> f a b

-- | Lift a unary tracing function into 'TraceFn'.
traceUnary :: (a -> (b, w)) -> TraceFn w '[a] b
traceUnary f = TraceFn (f . hHead)

-- | Lift a binary tracing function into 'TraceFn'.
traceBinary :: (a -> b -> (c, w)) -> TraceFn w '[a, b] c
traceBinary f = TraceFn $ \(HCons a (HCons b HNil)) -> f a b

-- | Lift a unary fallible function into 'ExceptFn'.
exceptUnary :: (a -> Either e b) -> ExceptFn e '[a] b
exceptUnary f = ExceptFn (f . hHead)

-- | Lift a binary fallible function into 'ExceptFn'.
exceptBinary :: (a -> b -> Either e c) -> ExceptFn e '[a, b] c
exceptBinary f = ExceptFn $ \(HCons a (HCons b HNil)) -> f a b
