-- | The duoidal arrow category @([->, Set], x, funny-tensor)@ from Chapter 5
-- of Nayan Rajesh, /Universal Algebra and Effectful Computation/ (arXiv:2504.10314).
--
-- An object of @[->, Set]@ is a function @embed :: a0 -> a1@ representing the
-- inclusion of pure terms into effectful terms. The funny tensor @a [] b@
-- (Definition 5.3) is the pushout of @a0 x b1 <- a0 x b0 -> a1 x b0@, which
-- allows /at most one/ component to be effectful, glued along the pure diagonal.
module Control.Category.Duoidal.Arrow
  ( -- * Objects and morphisms of [->, Set]
    ArrowObj (..)
  , ArrowHom (..)
  , arrowId
  , arrowComp
  , arrowUnit
  , isCommutativeSquare
  , isCommutativeSquareBy
    -- * Cartesian product (x)
  , arrowProd
  , bimapProd
    -- * Funny tensor ([]) — Definition 5.3 & Proposition 5.9
  , Funny1 (..)
  , arrowFunny
  , bimapFunny
  , funnySym
  , funnyToProd
  , eqFunnyByProd
    -- * Duoidal interchange law & unit structure — Definition 5.4 & Proposition 5.5
  , interchange
  , unitComult
  , unitMult
  , unitMap
  ) where

-- | An object of @[->, Set]@: an arrow @a_diamond : a0 -> a1@ in @Set@.
newtype ArrowObj a0 a1 = ArrowObj
  { embed :: a0 -> a1
  }

-- | A morphism in @[->, Set]@: a commutative square between @a@ and @b@.
data ArrowHom a0 a1 b0 b1 = ArrowHom
  { map0 :: a0 -> b0
  , map1 :: a1 -> b1
  }

-- | Identity morphism in @[->, Set]@.
arrowId :: ArrowHom a0 a1 a0 a1
arrowId = ArrowHom id id

-- | Composition of commutative squares in @[->, Set]@.
arrowComp :: ArrowHom b0 b1 c0 c1 -> ArrowHom a0 a1 b0 b1 -> ArrowHom a0 a1 c0 c1
arrowComp g f = ArrowHom (map0 g . map0 f) (map1 g . map1 f)

-- | Shared monoidal unit @I = id_1 : () -> ()@ for both @x@ and @[]@.
arrowUnit :: ArrowObj () ()
arrowUnit = ArrowObj id

-- | Check the commutative square condition @b_diamond . f0 == f1 . a_diamond@ at @x@
-- using standard syntactic equality on @b1@.
isCommutativeSquare
  :: Eq b1
  => ArrowObj a0 a1
  -> ArrowObj b0 b1
  -> ArrowHom a0 a1 b0 b1
  -> a0
  -> Bool
isCommutativeSquare = isCommutativeSquareBy (==)

-- | Check the commutative square condition with a custom equivalence relation
-- on @b1@ (required when @b1@ is a quotient type such as 'Funny1').
isCommutativeSquareBy
  :: (b1 -> b1 -> Bool)
  -> ArrowObj a0 a1
  -> ArrowObj b0 b1
  -> ArrowHom a0 a1 b0 b1
  -> a0
  -> Bool
isCommutativeSquareBy eqB1 a b f x =
  embed b (map0 f x) `eqB1` map1 f (embed a x)

-- | Cartesian product in @[->, Set]@: @(a x b)_diamond = a_diamond x b_diamond@.
arrowProd :: ArrowObj a0 a1 -> ArrowObj b0 b1 -> ArrowObj (a0, b0) (a1, b1)
arrowProd a b = ArrowObj $ \(x, y) -> (embed a x, embed b y)

-- | Bifunctorial action of cartesian product on morphisms.
bimapProd
  :: ArrowHom a0 a1 c0 c1
  -> ArrowHom b0 b1 d0 d1
  -> ArrowHom (a0, b0) (a1, b1) (c0, d0) (c1, d1)
bimapProd f g =
  ArrowHom
    (\(x, y) -> (map0 f x, map0 g y))
    (\(x, y) -> (map1 f x, map1 g y))

-- | Unquotiented representative of the target set @(a [] b)_1@ of the funny
-- tensor (Definition 5.3): the pushout of @a0 x b1 <- a0 x b0 -> a1 x b0@.
--
-- Quotient relation: @LeftPure x (embed b y) ~ RightPure (embed a x) y@.
-- Deliberately omits a syntactic 'Eq' instance so callers cannot accidentally
-- compare representatives without respecting the pushout quotient.
data Funny1 a0 a1 b0 b1
  = LeftPure a0 b1
  | RightPure a1 b0
  deriving (Show)

-- | Funny tensor of two objects in @[->, Set]@ (Definition 5.3).
--
-- The diagonal arrow sends @(x, y)@ to @LeftPure x (embed b y)@, which is
-- identified with @RightPure (embed a x) y@ in the pushout.
arrowFunny
  :: ArrowObj a0 a1
  -> ArrowObj b0 b1
  -> ArrowObj (a0, b0) (Funny1 a0 a1 b0 b1)
arrowFunny _ b = ArrowObj $ \(x, y) -> LeftPure x (embed b y)

-- | Bifunctorial action @(f [] g)@ induced by the universal property of the
-- pushout (Definition 5.3).
bimapFunny
  :: ArrowHom a0 a1 c0 c1
  -> ArrowHom b0 b1 d0 d1
  -> ArrowHom (a0, b0) (Funny1 a0 a1 b0 b1) (c0, d0) (Funny1 c0 c1 d0 d1)
bimapFunny f g =
  ArrowHom
    (\(x, y) -> (map0 f x, map0 g y))
    (\case
        LeftPure x y1 -> LeftPure (map0 f x) (map1 g y1)
        RightPure x1 y -> RightPure (map1 f x1) (map0 g y)
    )

-- | Symmetry isomorphism @a [] b -> b [] a@ (Proposition 5.9).
funnySym :: ArrowHom (a0, b0) (Funny1 a0 a1 b0 b1) (b0, a0) (Funny1 b0 b1 a0 a1)
funnySym =
  ArrowHom
    (\(x, y) -> (y, x))
    (\case
        LeftPure x y1 -> RightPure y1 x
        RightPure x1 y -> LeftPure y x1
    )

-- | Canonical lax monoidal comparison @(a [] b) -> (a x b)@ (Lemma 5.2).
-- Maps both pushout branches coherently into the cartesian product @a1 x b1@.
funnyToProd
  :: ArrowObj a0 a1
  -> ArrowObj b0 b1
  -> ArrowHom (a0, b0) (Funny1 a0 a1 b0 b1) (a0, b0) (a1, b1)
funnyToProd a b =
  ArrowHom
    id
    (\case
        LeftPure x y1 -> (embed a x, y1)
        RightPure x1 y -> (x1, embed b y)
    )

-- | Equivalence on 'Funny1' via the canonical lax comparison into @a1 x b1@.
--
-- Exact for /injective/ arrows (such as faithful pure-to-effectful inclusions).
-- Note: for non-injective arrows, this map can over-identify distinct pushout
-- classes when @embed a x == embed a x'@ with @y1@ outside the image of @embed b@.
eqFunnyByProd
  :: (Eq a1, Eq b1)
  => ArrowObj a0 a1
  -> ArrowObj b0 b1
  -> Funny1 a0 a1 b0 b1
  -> Funny1 a0 a1 b0 b1
  -> Bool
eqFunnyByProd a b u v =
  map1 (funnyToProd a b) u == map1 (funnyToProd a b) v

-- | Duoidal interchange law @zeta : (a x b) [] (c x d) -> (a [] c) x (b [] d)@
-- (Definition 5.4 & Proposition 5.5).
interchange
  :: ArrowHom
       ((a0, b0), (c0, d0))
       (Funny1 (a0, b0) (a1, b1) (c0, d0) (c1, d1))
       ((a0, c0), (b0, d0))
       (Funny1 a0 a1 c0 c1, Funny1 b0 b1 d0 d1)
interchange =
  ArrowHom
    (\((a, b), (c, d)) -> ((a, c), (b, d)))
    (\case
        LeftPure (a0, b0) (c1, d1) -> (LeftPure a0 c1, LeftPure b0 d1)
        RightPure (a1, b1) (c0, d0) -> (RightPure a1 c0, RightPure b1 d0)
    )

-- | Unit comultiplication @Delta_I : I -> I x I@ (Definition 5.4).
unitComult :: ArrowHom () () ((), ()) ((), ())
unitComult = ArrowHom (\() -> ((), ())) (\() -> ((), ()))

-- | Unit multiplication @mu_J : I [] I -> I@ (Definition 5.4).
unitMult :: ArrowHom ((), ()) (Funny1 () () () ()) () ()
unitMult = ArrowHom (\(_, _) -> ()) (const ())

-- | Unit comparison @iota : I -> I@ (Definition 5.4).
unitMap :: ArrowHom () () () ()
unitMap = arrowId
