module Test.Duoidal.Algebra (tests) where

import Control.Algebra.Effectful
import Control.Category.Duoidal.Context
import Control.Category.Effectful.Free
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Data.Kind (Type)
import Hedgehog
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Hedgehog (testProperty)

tests :: TestTree
tests =
  testGroup
    "Chapter 6.3: 2-Morphisms, Free Effectful Algebras & Naturality"
    [ testProperty "2-morphisms form a category with non-trivial carriers (Prop 6.2)" prop_transformationCategory
    , testProperty "naturalityPurePair & naturalityEffPair: length :: [()] -> Int (Def 6.1)" prop_naturalitySquare
    , testProperty "Free effectful multicategory folds polymorphically & respects sequencing" prop_freeEffectfulFold
    ]

-- Single abstract sort for the Counter theory, interpreted into two distinct carriers:
--   * ListCarrier: [()] (unary tally representation)
--   * IntCarrier:  Int  (integer representation)
data CounterSort = SNum

data SCounterSort (s :: CounterSort) where
  SSNum :: SCounterSort 'SNum

data ListCarrier
type instance Apply ListCarrier 'SNum = [()]

data IntCarrier
type instance Apply IntCarrier 'SNum = Int

-- Two-sorted signature for the Free Effectful Multicategory test
data CounterPureSig (xs :: [Type]) (b :: Type) where
  SigAdd :: CounterPureSig '[Int, Int] Int

data CounterEffSig (xs :: [Type]) (b :: Type) where
  SigTick :: CounterEffSig '[Int] Int

genSmall :: Gen Int
genSmall = Gen.int (Range.linear (-50) 50)

genTally :: Gen [()]
genTally = Gen.list (Range.linear 0 15) (pure ())

prop_transformationCategory :: Property
prop_transformationCategory = property $ do
  xs <- forAll genTally
  let eta :: Transformation SCounterSort PureFn ListCarrier IntCarrier
      eta = Transformation $ \SSNum -> pureUnary length
      eps :: Transformation SCounterSort PureFn IntCarrier IntCarrier
      eps = Transformation $ \SSNum -> pureUnary (* 2)
      del :: Transformation SCounterSort PureFn IntCarrier IntCarrier
      del = Transformation $ \SSNum -> pureUnary (+ 3)
      inp = HCons xs HNil
  runPureFn (component (compTrans idTrans eta) SSNum) inp
    === runPureFn (component eta SSNum) inp
  runPureFn (component (compTrans eta idTrans) SSNum) inp
    === runPureFn (component eta SSNum) inp
  let lhs = compTrans (compTrans del eps) eta
      rhs = compTrans del (compTrans eps eta)
  runPureFn (component lhs SSNum) inp === runPureFn (component rhs SSNum) inp
  runPureFn (component lhs SSNum) inp === (length xs * 2) + 3

prop_naturalitySquare :: Property
prop_naturalitySquare = property $ do
  xs <- forAll genTally
  ys <- forAll genTally
  let eta :: Transformation SCounterSort PureFn ListCarrier IntCarrier
      eta = Transformation $ \SSNum -> pureUnary length
      fAdd :: PureFn '[[()], [()]] [()]
      fAdd = pureBinary (++)
      gAdd :: PureFn '[Int, Int] Int
      gAdd = pureBinary (+)
      fTick :: TraceFn [String] '[[()]] [()]
      fTick = traceUnary (\a -> (a, ["tick:" <> show (length a)]))
      gTick :: TraceFn [String] '[Int] Int
      gTick = traceUnary (\n -> (n, ["tick:" <> show n]))
      -- Pure binary naturality square via generic helper:
      (addLhs, addRhs) = naturalityPurePair (SWCons SSNum (SWCons SSNum SWNil)) SSNum eta fAdd gAdd
      inp2 = HCons xs (HCons ys HNil)
  runPureFn addLhs inp2 === runPureFn addRhs inp2

  -- Effectful unary naturality square via generic helper:
  let (tickLhs, tickRhs) = naturalityEffPair (SWCons SSNum SWNil) SSNum eta fTick gTick
  runTraceFn tickLhs (HCons xs HNil) === runTraceFn tickRhs (HCons xs HNil)

prop_freeEffectfulFold :: Property
prop_freeEffectfulFold = property $ do
  a <- forAll (Gen.int (Range.linear (-10) (-1)))
  b <- forAll (Gen.int (Range.linear (-20) (-11)))
  s0 <- forAll genSmall
  let s1 = SCons SNil
      addC :: FreeEff CounterPureSig CounterEffSig '[Int, Int] Int
      addC = FEVal (FPOp SigAdd)
      tickC :: FreeEff CounterPureSig CounterEffSig '[Int] Int
      tickC = FEOp SigTick
      progLeftFirst = FESubst SNil s1 s1 (FESubst s1 s1 SNil addC tickC) tickC
      progRightFirst = FESubst s1 s1 SNil (FESubst SNil s1 s1 addC tickC) tickC
      interpP :: CounterPureSig xs r -> PureFn xs r
      interpP SigAdd = pureBinary (+)
      interpTrace :: CounterEffSig xs r -> TraceFn [String] xs r
      interpTrace SigTick = traceUnary (\x -> (x, ["tick:" <> show x]))
      interpExcept :: CounterEffSig xs r -> ExceptFn String xs r
      interpExcept SigTick = exceptUnary (\x -> if x < 0 then Left ("neg:" <> show x) else Right x)
      interpState :: CounterEffSig xs r -> StatefulFn Int xs r
      interpState SigTick = statefulUnary (\x s -> let s' = s + x in (s', s'))
      inp = HCons a (HCons b HNil)

  let (resL, logL) = runTraceFn (foldFreeEff interpP interpTrace progLeftFirst) inp
      (resR, logR) = runTraceFn (foldFreeEff interpP interpTrace progRightFirst) inp
  resL === a + b
  resR === a + b
  logL === ["tick:" <> show a, "tick:" <> show b]
  logR === ["tick:" <> show b, "tick:" <> show a]

  runExceptFn (foldFreeEff interpP interpExcept progLeftFirst) inp === Left ("neg:" <> show a)
  runExceptFn (foldFreeEff interpP interpExcept progRightFirst) inp === Left ("neg:" <> show b)

  let (stResL, stEndL) = runStatefulFn (foldFreeEff interpP interpState progLeftFirst) inp s0
      (stResR, stEndR) = runStatefulFn (foldFreeEff interpP interpState progRightFirst) inp s0
  stEndL === s0 + a + b
  stEndR === s0 + a + b
  stResL === (s0 + a) + (s0 + a + b)
  stResR === (s0 + b) + (s0 + b + a)
