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

The [compatibility patch](tools/cross-check/adapter.patch) is based on [LeanExport.Basic from Lean 4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Basic.lean) by Henrik Böving, copyright 2025 Lean FRO, LLC, under [Apache 2.0](tools/cross-check/LICENSE.lean4). The [export script](tools/cross-check/export.sh) checks the upstream file's SHA-256 and applies the patch in a separate directory. The adaptation uses Lean 4.19 syntax and APIs, maps the dependency of a string literal to the 4.19 constructor, supports fresh copies of repeated proofs and identifies itself as a backport. It preserves the upstream copyright notice.

The [reader compatibility patch](tools/term-check/reader.patch) adapts [LeanExport.Parse from Lean 4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Parse.lean) by Henrik Böving, copyright 2025 Lean FRO, LLC, under [Apache 2.0](tools/cross-check/LICENSE.lean4). It uses Lean 4.19 imports and the earlier JSON object representation and lookup. The [term comparison](tools/term-check/compare.sh) verifies hashes of both the upstream and patched reader, retains the copyright notice and compiles the reader in a temporary directory.

The [replay driver](tools/cross-check/Strict36.lean) follows the handling of quotient primitives in [LeanChecker](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean), distributed with the same license. The optional tools use separately installed executables from the 4.36.0 distribution, including Chris Bailey's [Nanoda](https://github.com/ammkrn/nanoda_lib). No compiled checker or exported proof archive is bundled here.

## Build dependencies

The compiler and dependency sources are fetched separately. [Lean and Lake](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) are pinned to 4.19.0. The following links give each package's repository license at the exact revision in the [Lake manifest](lake-manifest.json). File-specific notices remain with the respective projects.

| Package | Revision | License |
| --- | --- | --- |
| mathlib | [`c44e0c8ee63c`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| aesop | [`5d50b08dedd7`](https://github.com/leanprover-community/aesop/tree/5d50b08dedd7d69b3d9b3176e0d58a23af228884) | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| batteries | [`f5d04a9c4973`](https://github.com/leanprover-community/batteries/tree/f5d04a9c4973d401c8c92500711518f7c656f034) | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [`02dbd02bc00e`](https://github.com/leanprover/lean4-cli/tree/02dbd02bc00ec4916e99b04b2245b30200e200d0) | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
| importGraph | [`e6a9f0f5ee3c`](https://github.com/leanprover-community/import-graph/tree/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b) | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| LeanSearchClient | [`25078369972d`](https://github.com/leanprover-community/LeanSearchClient/tree/25078369972d295301f5a1e53c3e5850cf6d9d4c) | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| plausible | [`77e08eddc486`](https://github.com/leanprover-community/plausible/tree/77e08eddc486491d7b9e470926b3dbe50319451a) | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| proofwidgets | [`c4919189477c`](https://github.com/leanprover-community/ProofWidgets4/tree/c4919189477c3221e6a204008998b0d724f49904) | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| Qq | [`fa4f7f15d975`](https://github.com/leanprover-community/quote4/tree/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02) | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |

These notices cover the identified third-party material. The original KS manuscript and original project code have no project-wide license declaration in this snapshot.
