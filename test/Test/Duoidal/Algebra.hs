module Test.Duoidal.Algebra (tests) where

import Control.Algebra.Effectful
import Control.Category.Effectful
import Control.Category.Multicategory
import Control.Category.Premulticategory
import Data.HList.Context
import Hedgehog
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Language.CBV.Effectful
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Hedgehog (testProperty)

tests :: TestTree
tests =
  testGroup
    "Chapter 6.3: 2-Morphisms, Effectful Algebras & CBV EDSL"
    [ testProperty "2-morphisms form a category with non-trivial carriers (Prop 6.2)" prop_transformationCategory
    , testProperty "2-morphism naturality square: length :: [()] -> Int (Def 6.1)" prop_naturalitySquare
    , testProperty "CBV EDSL evaluates identically across algebras and respects sequencing" prop_cbvSequencing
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

genSmall :: Gen Int
genSmall = Gen.int (Range.linear (-50) 50)

genTally :: Gen [()]
genTally = Gen.list (Range.linear 0 15) (pure ())

prop_transformationCategory :: Property
prop_transformationCategory = property $ do
  xs <- forAll genTally
  -- Non-trivial 2-morphisms:
  --   eta : ListCarrier => IntCarrier  via length
  --   eps : IntCarrier  => IntCarrier  via (* 2)
  --   del : IntCarrier  => IntCarrier  via (+ 3)
  let eta :: Transformation SCounterSort PureFn ListCarrier IntCarrier
      eta = Transformation $ \SSNum -> pureUnary length
      eps :: Transformation SCounterSort PureFn IntCarrier IntCarrier
      eps = Transformation $ \SSNum -> pureUnary (* 2)
      del :: Transformation SCounterSort PureFn IntCarrier IntCarrier
      del = Transformation $ \SSNum -> pureUnary (+ 3)
      inp = HCons xs HNil
  -- Left and right identity
  runPureFn (component (compTrans idTrans eta) SSNum) inp
    === runPureFn (component eta SSNum) inp
  runPureFn (component (compTrans eta idTrans) SSNum) inp
    === runPureFn (component eta SSNum) inp
  -- Associativity: (del * eps) * eta == del * (eps * eta)
  let lhs = compTrans (compTrans del eps) eta
      rhs = compTrans del (compTrans eps eta)
  runPureFn (component lhs SSNum) inp === runPureFn (component rhs SSNum) inp
  runPureFn (component lhs SSNum) inp === (length xs * 2) + 3

prop_naturalitySquare :: Property
prop_naturalitySquare = property $ do
  xs <- forAll genTally
  ys <- forAll genTally
  -- Non-trivial 2-morphism eta : ListCarrier => IntCarrier (component = length)
  -- between two distinct TraceFn [String] algebras:
  --   F (ListCarrier): add = (++), tick xs logs length & returns xs
  --   G (IntCarrier):  add = (+),  tick n  logs n      & returns n
  let eta :: Transformation SCounterSort PureFn ListCarrier IntCarrier
      eta = Transformation $ \SSNum -> pureUnary length
      etaFn = component eta SSNum
      etaEff :: TraceFn [String] '[[()]] Int
      etaEff = embedPure etaFn
      fAdd :: PureFn '[[()], [()]] [()]
      fAdd = pureBinary (++)
      gAdd :: PureFn '[Int, Int] Int
      gAdd = pureBinary (+)
      fTick :: TraceFn [String] '[[()]] [()]
      fTick = traceUnary (\a -> (a, ["tick:" <> show (length a)]))
      gTick :: TraceFn [String] '[Int] Int
      gTick = algTick traceCounterAlgebra
      s1 = SCons SNil
      -- Naturality square for pure binary op:
      --   length (xs ++ ys) == length xs + length ys
      addLhs = mcComp etaFn (APCons (SCons s1) fAdd APNil)
      addRhs = mcComp gAdd (APCons s1 etaFn (APCons s1 etaFn APNil))
      inp2 = HCons xs (HCons ys HNil)
  runPureFn addLhs inp2 === runPureFn addRhs inp2

  -- Naturality square for effectful unary op:
  --   J(length) . tick_F == tick_G . J(length)
  let tickLhs = pmSubst SNil s1 SNil etaEff fTick
      tickRhs = pmSubst SNil s1 SNil gTick etaEff
  runTraceFn tickLhs (HCons xs HNil) === runTraceFn tickRhs (HCons xs HNil)

prop_cbvSequencing :: Property
prop_cbvSequencing = property $ do
  a <- forAll (Gen.int (Range.linear (-10) (-1)))
  b <- forAll (Gen.int (Range.linear (-20) (-11)))
  s0 <- forAll genSmall
  let s1 = SCons SNil
      progLeftFirst :: CompTerm '[Int, Int] Int
      progLeftFirst =
        CSubst SNil s1 s1 (CSubst s1 s1 SNil (CVal VAdd) CTick) CTick
      progRightFirst :: CompTerm '[Int, Int] Int
      progRightFirst =
        CSubst s1 s1 SNil (CSubst SNil s1 s1 (CVal VAdd) CTick) CTick
      inp = HCons a (HCons b HNil)

  let (resL, logL) = runTraceFn (evalComp traceCounterAlgebra progLeftFirst) inp
      (resR, logR) = runTraceFn (evalComp traceCounterAlgebra progRightFirst) inp
  resL === a + b
  resR === a + b
  logL === ["tick:" <> show a, "tick:" <> show b]
  logR === ["tick:" <> show b, "tick:" <> show a]

  runExceptFn (evalComp exceptCounterAlgebra progLeftFirst) inp === Left ("neg:" <> show a)
  runExceptFn (evalComp exceptCounterAlgebra progRightFirst) inp === Left ("neg:" <> show b)

  let (stResL, stEndL) = runStatefulFn (evalComp statefulCounterAlgebra progLeftFirst) inp s0
      (stResR, stEndR) = runStatefulFn (evalComp statefulCounterAlgebra progRightFirst) inp s0
  stEndL === s0 + a + b
  stEndR === s0 + a + b
  stResL === (s0 + a) + (s0 + a + b)
  stResR === (s0 + b) + (s0 + b + a)
