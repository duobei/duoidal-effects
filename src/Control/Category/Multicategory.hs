-- | Pure multicategories (Chapter 3.2 of arXiv:2504.10314).
--
-- A multicategory models pure computation where simultaneous substitution
-- @t(u1, ..., un)@ is order-independent.
module Control.Category.Multicategory
  ( Multicategory (..)
  , PureFn (..)
  , pureUnary
  , pureBinary
  ) where

import Control.Category.Duoidal.Context
import Data.Kind (Type)

-- | A multicategory with simultaneous substitution (Definition 3.1, Ch. 3.2).
class Multicategory (m :: [Type] -> Type -> Type) where
  -- | Identity morphism @id_A : [A] -> A@.
  mcId :: m '[a] a

  -- | Simultaneous substitution @t(u1, ..., un)@.
  mcComp :: m (Targets ps) b -> AllPure m ps -> m (FlatInputs ps) b

-- | The canonical multicategory @Set@ of pure multi-argument functions.
newtype PureFn (xs :: [Type]) (b :: Type) = PureFn
  { runPureFn :: HList xs -> b
  }

instance Multicategory PureFn where
  mcId = PureFn hHead
  mcComp (PureFn f) args = PureFn (f . evalAllPure args)

evalAllPure :: AllPure PureFn ps -> HList (FlatInputs ps) -> HList (Targets ps)
evalAllPure APNil HNil = HNil
evalAllPure (APCons sd (PureFn u) rest) xs =
  let (xd, xrest) = hSplit sd xs
   in HCons (u xd) (evalAllPure rest xrest)

-- | Lift a unary pure Haskell function into 'PureFn'.
pureUnary :: (a -> b) -> PureFn '[a] b
pureUnary f = PureFn (f . hHead)

-- | Lift a binary pure Haskell function into 'PureFn'.
pureBinary :: (a -> b -> c) -> PureFn '[a, b] c
pureBinary f = PureFn $ \(HCons a (HCons b HNil)) -> f a b
