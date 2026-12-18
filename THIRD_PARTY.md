# Third-party attribution

## Adapted Lean proofs

Four files include adaptations from the [October Wilson Yang–Mills submission](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) at commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The original code was released under the [Apache License 2.0](third_party/OpenAI-YM-20261028/LICENSE). Each local file describes its modifications at the top.

| Original proof | Adaptation in this project |
| --- | --- |
| [PiDensity.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/F05/PiDensity.lean) | [Product densities for finite collections of measures](KSRefinement/YMProductDensity.lean) |
| [Stein.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Primitives/CONNECTED_GAUSSIAN_CUMULANTS/Stein.lean) | [Gaussian density and derivatives](KSRefinement/YMGaussian.lean) and [integration by parts for arbitrary positive variance](KSRefinement/YMStein.lean) |
| [GaussianIBP.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PertExtension/GaussianIBP.lean) | [Pairing recursion for linear observations](KSRefinement/YMWick.lean) |

The product-density argument also adapts part of [Mathlib's finite product integral proof](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/MeasureTheory/Integral/Pi.lean#L77-L112). Copyright © 2023 Xavier Roblot. All rights reserved. The [Mathlib license](third_party/OpenAI-YM-20261028/third_party_licenses/Mathlib-LICENSE.txt) is included.

The upstream [NOTICE](third_party/OpenAI-YM-20261028/NOTICE) and [third-party inventory](third_party/OpenAI-YM-20261028/THIRD_PARTY.md) are reproduced verbatim. They describe the full upstream distribution, including material outside these adaptations. [External sources](docs/ExternalSources.md) records the proof correspondence and the checks of the three inspected archives. Reproducing those checks is optional. Building the KS library does not require a checkout of any Yang–Mills repository.

## Optional kernel check

The current tools use the bundled Lean 4.37.1 reader and writer. The two patches below are retained for historical reference.

The [compatibility patch](tools/cross-check/adapter.patch) is based on [LeanExport.Basic from Lean 4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Basic.lean) by Henrik Böving, copyright 2025 Lean FRO, LLC, under [Apache 2.0](tools/cross-check/LICENSE.lean4). The [export script](tools/cross-check/export.sh) formerly checked the upstream file's SHA-256 and applied the patch in a separate directory. The adaptation uses Lean 4.19 syntax and APIs, maps the dependency of a string literal to the 4.19 constructor, supports fresh copies of repeated proofs and identifies itself as a backport. It preserves the upstream copyright notice.

The [reader compatibility patch](tools/term-check/reader.patch) adapts [LeanExport.Parse from Lean 4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Parse.lean) by Henrik Böving, copyright 2025 Lean FRO, LLC, under [Apache 2.0](tools/cross-check/LICENSE.lean4). It uses Lean 4.19 imports and the earlier JSON object representation and lookup. The [term comparison](tools/term-check/compare.sh) formerly verified hashes of both the upstream and patched reader, retained the copyright notice and compiled the reader in a temporary directory.

The [replay driver](tools/cross-check/Strict.lean) follows the handling of quotient primitives in [LeanChecker](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean), distributed with the same license. The optional tools use executables from the 4.37.1 distribution, including Chris Bailey's [Nanoda](https://github.com/ammkrn/nanoda_lib). No compiled checker or exported proof archive is bundled here.

## Build dependencies

The compiler and dependency sources are fetched separately. [Lean and Lake](https://github.com/leanprover/lean4/blob/v4.37.1/LICENSE) are pinned to 4.37.1. The following links give each package's repository license at the exact revision in the [Lake manifest](lake-manifest.json). File-specific notices remain with the respective projects.

| Package | Revision | License |
| --- | --- | --- |
| mathlib | [`58f6e1abecd1`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/LICENSE) |
| aesop | [`ca855b22e68c`](https://github.com/leanprover-community/aesop/tree/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2) | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2/LICENSE) |
| batteries | [`18769424d1fb`](https://github.com/leanprover-community/batteries/tree/18769424d1fbdc9c879be31a1c59d2f3aa5622b1) | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/LICENSE) |
| Cli | [`34f029c3662d`](https://github.com/leanprover/lean4-cli/tree/34f029c3662d55f9d83b8231c636030769aaa555) | [MIT](https://github.com/leanprover/lean4-cli/blob/34f029c3662d55f9d83b8231c636030769aaa555/LICENSE) |
| importGraph | [`f0ec96a5dd1e`](https://github.com/leanprover-community/import-graph/tree/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4) | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4/LICENSE) |
| LeanSearchClient | [`bb1df0f7eae8`](https://github.com/leanprover-community/LeanSearchClient/tree/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c) | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c/LICENSE) |
| plausible | [`a8bf4891aaf6`](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/a8bf4891aaf66ddc65658bd750547a9bf92d24e9/LICENSE) |
| proofwidgets | [`b73b2425e20b`](https://github.com/leanprover-community/ProofWidgets4/tree/b73b2425e20b658d63cd5ae2ed30be6348834470) | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/b73b2425e20b658d63cd5ae2ed30be6348834470/LICENSE) |
| Qq | [`18f91fdfbd84`](https://github.com/leanprover-community/quote4/tree/18f91fdfbd847b5caa9f53cab0431d61a070bb7e) | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/18f91fdfbd847b5caa9f53cab0431d61a070bb7e/LICENSE) |

These notices cover the identified third-party material. The original KS manuscript and original project code have no project-wide license declaration in this snapshot.
