-- | Standalone example: fine-grained Call-by-Value (CBV) counter/logger EDSL
-- built directly on 'Control.Category.Effectful.Free', interpreted into three
-- distinct effectful algebras ('StatefulFn', 'TraceFn', 'ExceptFn').
module Main (main) where

import Control.Category.Duoidal.Context
import Control.Category.Effectful.Free
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Data.Kind (Type)

data CounterPure (xs :: [Type]) (b :: Type) where
  OpAdd :: CounterPure '[Int, Int] Int

data CounterEff (xs :: [Type]) (b :: Type) where
  OpTick :: CounterEff '[Int] Int

interpPure :: CounterPure xs b -> PureFn xs b
interpPure OpAdd = pureBinary (+)

interpStateful :: CounterEff xs b -> StatefulFn Int xs b
interpStateful OpTick = statefulUnary (\x s -> let s' = s + x in (s', s'))

interpTrace :: CounterEff xs b -> TraceFn [String] xs b
interpTrace OpTick = traceUnary (\x -> (x, ["tick:" <> show x]))

interpExcept :: CounterEff xs b -> ExceptFn String xs b
interpExcept OpTick = exceptUnary (\x -> if x < 0 then Left ("neg:" <> show x) else Right x)

main :: IO ()
main = do
  let s1 = SCons SNil
      addC = FEVal (FPOp OpAdd)
      tickC = FEOp OpTick
      -- Left-to-right: tick slot 0 first, then tick slot 1, then add
      progL = FESubst SNil s1 s1 (FESubst s1 s1 SNil addC tickC) tickC
      -- Right-to-left: tick slot 1 first, then tick slot 0, then add
      progR = FESubst s1 s1 SNil (FESubst SNil s1 s1 addC tickC) tickC
      inp = HCons (-2) (HCons (-5) HNil)
  putStrLn $ "Stateful (L-to-R): " <> show (runStatefulFn (foldFreeEff interpPure interpStateful progL) inp 10)
  putStrLn $ "Stateful (R-to-L): " <> show (runStatefulFn (foldFreeEff interpPure interpStateful progR) inp 10)
  putStrLn $ "Trace    (L-to-R): " <> show (runTraceFn (foldFreeEff interpPure interpTrace progL) inp)
  putStrLn $ "Trace    (R-to-L): " <> show (runTraceFn (foldFreeEff interpPure interpTrace progR) inp)
  putStrLn $ "Except   (L-to-R): " <> show (runExceptFn (foldFreeEff interpPure interpExcept progL) inp)
  putStrLn $ "Except   (R-to-L): " <> show (runExceptFn (foldFreeEff interpPure interpExcept progR) inp)
