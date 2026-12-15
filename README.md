# duoidal-effects

An executable Haskell encoding of Nayan Rajesh's MSc dissertation,
[*Universal Algebra and Effectful Computation*](https://arxiv.org/abs/2504.10314)
(University of Oxford, arXiv:2504.10314), paired with **Hedgehog** property tests
verifying every categorical law, centrality theorem, non-commutativity witness,
generic naturality square, and the bidirectional equivalence between effectful
multicategories and duoidally enriched multicategories.

## Architecture (Mapped to the Paper)

| Module | Paper Section | What It Encodes |
|---|---|---|
| `Control.Category.Duoidal.Context` | Ch. 3–6 | Type-level contexts (`++`, `Targets`, `FlatInputs`), `HList`, `SList`, `AllPure`, and the `OneEffectful` GADT (including nullary `EffNil`) |
| `Control.Category.Duoidal.Arrow` | Ch. 5 (Def 5.3–5.4, Prop 5.5, 5.9) | Arrow category `([->, Set], x, [])`, unquotiented funny tensor `Funny1`, quotient equality `eqFunnyByProd`, symmetry, lax comparison `funnyToProd`, and duoidal interchange law `zeta` |
| `Control.Category.Multicategory` | Ch. 3.2 | Pure `Multicategory` and `PureFn` (`Set`) |
| `Control.Category.Premulticategory` | Ch. 4.1 (Def 4.1, Ex 4.7) | `Premulticategory` unary slot substitution `pmSubst`, plus `StatefulFn s`, `TraceFn w`, and `ExceptFn e` |
| `Control.Category.Effectful` | Ch. 4.2 (Def 4.1, Eq 4.1.4) | `EffectfulMulticategory (C0, C1, J)` with centrality-preserving pure inclusion `embedPure` |
| `Control.Category.Effectful.Free` | Ch. 3–4 | Free effectful multicategory (`FreePure` / `FreeEff`) over any two-sorted signature with universal folds `foldFreePure` / `foldFreeEff` |
| `Control.Category.Enriched.Duoidal` | Ch. 6.1–6.2 (Def 6.4, Lemma 6.7) | `DuoidalMulticategory` (`psub`, `esub`, `esubBinaryFunny`) and zero-`unsafeCoerce` bidirectional equivalence (`esubFromEffectful` / `substFromDuoidal`) |
| `Control.Algebra.Effectful` | Ch. 6.3 (Def 6.1–6.3, Prop 6.2) | Non-identity-carrier `EffectfulMorphism`, sort-witnessed 2-morphisms (`Transformation`), and generic n-ary naturality square builders (`naturalityPurePair` / `naturalityEffPair`) |

See [`examples/CounterCBV.hs`](examples/CounterCBV.hs) for a standalone Call-by-Value
EDSL built on `Control.Category.Effectful.Free` and interpreted into stateful,
tracing, and exceptional algebras.

## Why `OneEffectful`?

The central insight of Rajesh's thesis is that the funny tensor `a [] b` on
`[->, Set]` is the pushout gluing `a0 x b1` and `a1 x b0` along `a0 x b0` —
allowing **at most one** component to be effectful. Enriching a multicategory in
`([->, Set], x, [])` therefore forbids simultaneous substitution of two
non-commuting effectful terms while permitting arbitrary simultaneous pure
substitution. In Haskell, `OneEffectful` encodes this pushout invariant
directly in the type system, and `esubBinaryFunny` bridges `Funny1` directly to
binary `esub`.

## Build, Test & Docs

Tested with **GHC 9.6.3, 9.8.4, and 9.10.3** (`GHC2021`). The library itself
depends only on `base`.

```bash
cabal build all
cabal test all --test-show-details=direct
cabal run duoidal-effects-example
cabal haddock lib:duoidal-effects
```

## License

MIT
