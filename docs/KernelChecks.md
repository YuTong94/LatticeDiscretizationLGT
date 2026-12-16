# Cross-checking the proof terms

The [ordinary build](Verification.md) still uses Lean 4.19.0 and the pinned mathlib. The additional check sends proof terms, types and their dependencies to separate checkers. The later compiler runs in a temporary directory, without a newer mathlib or a change to the project's toolchain.

## Final proof and revised paper

The check used commit `fa2931acaba9192077abcb624c399bdd66d75fd9`. It includes [the physical theorem](../KSRefinement/PaperStatement.lean#L33), [the change of units](../KSRefinement/PaperUnits.lean#L156) and [the uniform choice of thresholds](../KSRefinement/PaperHistory.lean#L97). The 1,687 files in `sources.sha256` matched the contents of that commit. All 38 theorem names in [the export list](../tools/cross-check/roots.txt) agreed with the set checked for independence of Section 11 in [the pinned audit](../Audit.lean).

| Check | Scope and outcome |
| --- | --- |
| Lean 4.19.0 build and axiom audit | Passed for 25,002 safe project declarations in 1,670 modules. Only `propext`, `Quot.sound` and `Classical.choice` occurred |
| Pinned project replay | Accepted 24,967 declarations including all 17,903 theorem entries. This count includes 53 repeated proofs. Replay excluded 35 partial recursion helpers and 5,511 unsafe runtime entries |
| Lean 4.36.0 | Accepted 89,443 declarations including 67,287 theorems, starting from an empty kernel environment. All 38 named roots passed |
| Nanoda 0.4.17 | Accepted the same 89,443 declarations with no errors. Its axiom list agreed with the pinned audit |
| Bundled Lean 4.36.0 `leanchecker-paranoid` | Accepted the same complete archive using Lean’s own command-line interface to the default kernel |
| [Term comparison](#comparing-terms-with-the-compiled-project) | Matched all 89,443 declarations against the pinned build, including all 24,967 project entries and the 53 repeated proofs |

Each checker accepted an unmodified proof of `Nat.add_comm` and rejected the invalid control before reading the research proof. The two Lean 4.36.0 runs use the same kernel through different drivers. Nanoda supplies the independent implementation. The term comparison also rejected two type-correct changes to that control, one in its statement and one in its proof.

The [manuscript index](Correspondence.md) checked 260 labels and matched all 1,733 cited declarations to the export by original name, module and kind. The [statement guide](StatementAudit.md) distinguishes the 1,530 citations used by the theorem itself from the 203 checked separately.

These SHA-256 digests identify the files used in this run. The first four are in the archive written by [the export script](../tools/cross-check/export.sh). The last is the [paper at the time of the audit](https://github.com/YuTong94/LatticeDiscretizationLGT/blob/e809653e375ffe59c275e77656ab977e084855c9/paper/KS_spatial_refinement.pdf), produced by two matching builds.

```text
80480dc1d93ba1e756a897759e93c66e786f2ecf2e948bf28afbf35c337ea6ce  proof.jsonl
5f48101e8f4444df2ba1b828215e6e376a9cc62b6d703b0fea9b8e385ed80826  manifest.tsv
ef157fff95bd4aa90ce0b4812382b09e7c31ed1442b950190ee53fea2228cba4  roots.txt
9d55c764779e8135f62ae4fcc5c6ba3ce3c60931d8e1b8277a8d1fb672552e8f  sources.sha256
f9eda73c0612051d0201465e4f529a961028a48d41c649fe14fea838fa05681f  paper/KS_spatial_refinement.pdf
```

The sources elaborate under 4.19.0. The newer kernel receives the exported terms, including their logical dependencies, in an isolated directory. The checks do not establish that the source compiles against a newer Mathlib.

## Change of units

The export at `3d09f76` included [the change of physical units](../KSRefinement/PaperUnits.lean). The structural comparison matched 89,436 declarations, including 67,281 theorems, against both the main build and a second build that recompiled the units module and the root. Nanoda 0.4.17 accepted all 89,436 declarations. The two Lean 4.36 checks on that snapshot were interrupted. The [final verification](#final-proof-and-revised-paper) covers the units proof in the complete project.

## Matrix representation and ordered contours

The [proof at `72fd914`](../KSRefinement/PaperLink.lean) includes the matrix Haar probability, signed lifts of the initial base point and the action of the defining matrices on vector-valued wave functions. The sources used by the export are unchanged through `4cc2384`. At that revision the [citation check](../paper/verify.sh) located all 1,694 cited names with their original modules and kinds. It also checked the links to the identifiers in each source file.

The pinned build checked 24,967 safe declarations including 17,872 theorem entries. Replay accepted 24,932 entries and rechecked 53 repeated proofs. A second checkout used the independently compiled modules of `9bba2a2` and rebuilt the changed contour module, the two new modules and the root. Both checkouts passed the audit and replay. The structural comparison matched all 89,408 declarations against **each** build.

Lean 4.36.0 replayed the 89,408 declarations, including 67,256 theorems, from an empty environment and checked the 33 named roots. Nanoda 0.4.17 also accepted all 89,408 entries. Each checker accepted the valid control and rejected the incorrect one. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

```text
47c5fce0d9f0b03adcc90fa38166ddb125d46b2a24ccb38eabab8a89754072f8  proof.jsonl
2ed6d1ec6d97ea7cf3e9a6d6e4de0923d987094108e470beed46999ea1c04a4c  manifest.tsv
94844c3f8ff61feb378aeb81b1f586c2687eb48d10b3a549390b52d2731b8f3a  roots.txt
2a05f84958db25403882b8d0abfb9b3203b6dce25caf84f997c60851df3a6b42  sources.sha256
```

## Complete Wilson comparison and exceptional event

The [mathematical sources](../KSRefinement.lean) at `9bba2a248cbfa351ebd54140caccd5b62c43e0d4` are unchanged through `55d719d`. They include `KS.Paper.theorem_P`, the heat comparison `KS.SpatialFlow.Local.heat_to_loops` and the measurable exceptional event in `KS.PhysicalParameters.Trajectory.observable_tail`. All 1,666 distinct declarations cited at `55d719d` occurred under the expected names, modules and kinds in the export.

| Check | Result |
| --- | --- |
| Pinned Lean 4.19.0 | 24,895 safe declarations and 17,814 theorem entries in 1,667 project modules |
| Project replay | 24,860 entries including 53 repeated proofs. The export omits 35 partial recursion helpers and 5,503 unsafe runtime entries |
| [Structural comparison](#comparing-terms-with-the-compiled-project) | 89,317 declarations including 67,181 theorems matched the original compiled declarations, counting dependencies |
| Lean 4.36.0 | From an empty kernel environment all 89,317 declarations passed, including the 28 named roots |
| Lean 4.36.0 bundled `leanchecker-paranoid` | Passed the full export |
| Nanoda 0.4.17 | All 89,317 declarations passed. The axioms were `propext`, `Classical.choice` and `Quot.sound` |

The Lean 4.36.0 replay ran from the beginning after an interruption. All three external checks accepted the valid control and rejected the incorrect proof. The comparison also distinguished the two type-correct changes to the control. The [citation audit](../paper/verify.sh) matched the export.

A separate checkout at `9bba2a2` started with the pinned dependency cache and no project object files. It rebuilt all 1,667 project modules and passed the pinned audit and the replay of 24,860 entries. The source hashes matched the archive and the structural comparison against this second build matched all 89,317 declarations, including the 53 repeated proofs. This comparison is independent of which local object files happened to be current when the export was produced.

```text
520ec64329760cb89b8f8fc2c130382736619a9e70f472bb1c9afcea0f79a68c  proof.jsonl
c5e2109424ce2c607dbb19a97ce8baaf88bee36f9cdc57125c1f3bdb3b2a8b77  manifest.tsv
85b05a7be5d9ebcde50607884b64e7f544cdd49259d58800b7f3b7910edde647  roots.txt
5b39a776e141d9124992b57d5ac9e7dea5778c02be867456945bec7a73cb6a69  sources.sha256
```

## Short slabs and finite-energy minima

All mathematical sources at `5dedd91e1f040e706d226691e62dfe0678b6e5fd` are covered by the following run. This snapshot includes the exact Haar prefactor, all finite transport orders, and the comparison of the phase with every absolutely continuous, finite-energy path. The list of 19 named roots includes `KS.Paper.theorem_P` and `KS.Paper.K1_global`.

| Check | Result |
| --- | --- |
| Lean 4.19.0 | The audit checked 24,725 safe declarations in 1,652 modules, including 17,693 theorem entries |
| Fresh 4.19 project replay | 24,690 entries passed, with 52 repeated proofs rechecked |
| Lean 4.36.0 | From an empty kernel environment, 89,133 declarations passed, including 67,046 theorems. The manifest matched all 24,690 project entries |
| Lean 4.36.0 bundled `leanchecker-paranoid` | Accepted the same export |
| Nanoda 0.4.17 | Accepted all 89,133 declarations. The axiom list was `propext`, `Quot.sound`, `Classical.choice` |

All three external checks accepted the valid control and rejected the substituted proof of `Nat.add_comm`. An interrupted 4.36 process was restarted from the beginning. The independent runs used the following files.

```text
e612a549b681db1c3cebcc2aa17b5326ed92657dbae0e2e55ce446066f5e375e  proof.jsonl
24bcbbbb1270800e4e5b3cf51e4df880ee4ec635c1e00a3735d95b18145f6101  manifest.tsv
782190a7bbc5a91af8eedaecf5e48e416d162b5ca4ea2f636e062e1369e160bf  sources.sha256
```

## First check of the manuscript interface

The snapshot containing [PaperStatement](../KSRefinement/PaperStatement.lean) and the Pauli, Hamiltonian and flow identities was checked independently after the first full run. The [requested results](../tools/cross-check/roots.txt) then numbered 14. The two additional checks used the same file and both negative controls ran again.

| Test | Result |
| --- | --- |
| Lean 4.19.0 build and audit | Passed for 24,511 safe declarations including 17,538 theorem entries in 1,632 modules |
| Fresh Lean 4.19.0 project replay | Passed for 24,476 entries including all 17,538 theorem entries, with 51 repeated proofs checked separately |
| Lean 4.36.0 from the empty kernel environment | Passed for 88,629 declarations including 66,633 theorems, after verifying the presence and kind of every project entry |
| Nanoda 0.4.17 | Accepted all 88,629 declarations with only the three permitted axioms |

```text
c7eecb01ef5a41d5f8829b3a62039dd33216a7d6bf58b84d90d7de591a2c5973  proof.jsonl
0e53c9ead0798abc09586aefa3b70f88641eecfc52458c811cd01023da203f87  manifest.tsv
9f67016120300644c9768ca06dc210672c095741133b1dcd683ca0eb0b50a959  sources.sha256
```

The source manifest covers the library, import root, audit and verification programs, dependency pins and cross-check tools. It excludes the paper, documentation and generated files.

## Initial whole-project check

The first complete cross-check used the mathematical sources at `7149446317bf9513d6700c43ab3441a5b944fd45` on Linux x86-64. This snapshot includes the single-logarithm bound for the quadratic field. It includes modules outside the dependency graph of (P).

| Check | Scope | Result |
| --- | --- | --- |
| Pinned build and axiom audit | 1,626 project modules, 24,444 safe declarations, 17,488 theorem entries | Passed |
| Fresh project replay in Lean 4.19.0 | 24,409 project entries against their imported dependencies | Passed |
| Lean 4.36.0 from an empty kernel environment | 88,429 declarations, including 66,460 theorems, with all 24,409 project entries present | Passed |
| Lean 4.36.0 bundled `leanchecker-paranoid` | Complete export, after the same two control cases | Passed |
| Nanoda 0.4.17 (Rust) | The same 88,429 declarations | Passed |
| Con-Ron and Con-Leche, bundled with Lean 4.36.0 | Both declined to process the 4.19 definition of `Nat.ble` | No certificate |

A preliminary export starting at the first ten names in [the theorem list](../tools/cross-check/roots.txt) at `7c29d31` contained 81,767 declarations. Both Lean 4.36.0 and Nanoda accepted that export as well. The larger run additionally checks mathematical lemmas unused by the main theorem. The [Section 11 dependency audit](../Audit.lean) is a separate test of which lemmas enter (P).

The whole-project export was reproduced byte for byte. The checksums below identify that snapshot, with the file name shown by the script.

```text
c1505b289f9f9ea89aa404da9ef723d9372bbf913c699cf98e3765d52b7c5790  proof.jsonl
145680cd38f770dd98a9e67435e10e4c10e1431088bdde8dcfd175f8c917af1f  manifest.tsv
```

## Reproduce the check

Run on Linux with Bash, Python 3, GNU patch and coreutils, the dependencies from the [build instructions](Verification.md) and the official [Lean 4.36.0 distribution](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/). Install the extra toolchain alongside the original. Keep the original active in the repository.

```sh
elan toolchain install leanprover/lean4:v4.36.0
bash verify.sh
work=$(mktemp -d)
bash tools/cross-check/export.sh "$work/run"
bash tools/term-check/compare.sh "$work/run"
bash paper/verify.sh --export "$work/run/manifest.tsv"
bash tools/cross-check/check.sh "$work/run"
bash tools/cross-check/check.sh "$work/run" paranoid
```

With an unpacked distribution, set `KS_LEAN_436` to its absolute root directory. The [export script](../tools/cross-check/export.sh) expects a new directory. It checks the compiler revisions and the source hashes before and after, runs the pinned build, then builds a small exporter outside the checkout. The archive is about 800 MiB. Keep several GiB of space available for the two compilers, binaries, logs and temporary data. Run [check.sh](../tools/cross-check/check.sh) on a directory generated locally from reviewed sources. It compiles a replay driver in that directory.

The optional second argument of `tools/cross-check/check.sh` selects one checker. Use `lean` or `nanoda` to repeat a single half of the default check. The `official` and `paranoid` modes use Lean's bundled command-line checkers directly. The `con-ron` and `con-leche` modes reproduce the compatibility test. They stop at the older natural-number comparison, which separately matches zero against zero and against a successor in [4.19](https://github.com/leanprover/lean4/blob/v4.19.0/src/Init/Prelude.lean). [4.36](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean) combines those cases. We retained the original term. A checker declining a definition supplies no evidence either way about later theorems.

## What the export preserves

* [ExportProject.lean](../tools/cross-check/ExportProject.lean) reads the module records, including private declarations. Its tab-separated manifest records source module, kind, exported name and original name. It requires the root module to consist of imports. Each additional occurrence of a generated theorem is type-checked with the same statement under a fresh name. This retains every theorem entry, including repeated proofs.
* The export excludes unsafe runtime entries and partial helpers ending in `._unsafe_rec`. The pinned axiom audit includes the latter. All logical dependencies, including those in Lean's standard library and mathlib, are exported recursively. The [adapter](../tools/cross-check/adapter.patch) backports Lean's [NDJSON writer](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Basic.lean). It adjusts library interfaces, reads the kernel map for the freshly checked duplicate theorems and uses the 4.19 name `String.mk` for the implicit dependency of string literals. It keeps the upstream erasure of expression metadata and normalization of the `let` optimization flag.
* [Strict36.lean](../tools/cross-check/Strict36.lean) checks that each manifest entry occurs, has the stated kind and is unique. It rejects unsafe, partial or repeated declarations. It checks both names and types of the three allowed axioms against a separate `Init.Core` reference, then replays the file in an empty kernel environment at trust level zero. As in the stock [Lean checker](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean), the kernel introduces all four quotient primitives in one step. The driver compares the resulting types, universe parameters and available values with the parsed terms and checks the requested theorem names. Constructors and recursors are regenerated by the kernel.
* [Nanoda](https://lean-lang.org/doc/reference/latest/External-Kernels/) reads the same bytes through its own parser and type checker. The [configuration](../tools/cross-check/nanoda.json) treats any axiom outside `propext`, `Classical.choice` and `Quot.sound` as an error. The driver checks archive hashes before and after replay.
* A [negative control](../tools/cross-check/negative.py) changes only the last proof in a separate export of `Nat.add_comm`, substituting the proposition for its proof. Each selected checker must accept the unmodified sample and reject the modified one with a type error before it processes the research proof. In a separate trial the bundled Lean4Lean executable aborted while reporting the control error. It is excluded from the reported successful checks.

## Comparing terms with the compiled project

The [term comparison](../tools/term-check/compare.sh) reads the entire saved proof export with a [compatibility patch](../tools/term-check/reader.patch) for the [Lean 4.36.0 reader](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Parse.lean). It runs in a temporary directory with the pinned Lean 4.19.0 compiler. The patch changes imports, visibility and access to JSON fields. The script checks hashes before and after patching and preserves the original attribution.

[Compare.lean](../tools/term-check/Compare.lean) enumerates project entries from the original module records, independently of the export manifest. It checks the types and bodies, including the separate occurrences of generated proofs. For every other entry the reference is the declaration of that name in the pinned kernel environment. It also checks the universe parameters, declaration kinds, reducibility hints, constructors, recursor rules and presence of referenced constants. Comparison uses Lean's alpha equivalence for expressions, so binder names and binder annotations do not matter. The writer discards expression metadata and clears the optimization flag on local definitions. These are the only extra changes permitted by the comparison. No beta reduction or proof irrelevance is used to compare terms.

The [controls](../tools/term-check/expand.py) wrap first the statement and then the proof of `Nat.add_comm` in an application of the identity function. Both resulting declarations still type-check in the empty 4.36 kernel. The comparison must reject the respective changed type and changed body. It must also accept the original file and reject a proof replaced by its type. These tests distinguish preservation of the original terms from successful type checking.

## Why check beyond the pinned build

The [4.19 release](https://lean-lang.org/doc/reference/latest/releases/v4.19.0/) predates several kernel fixes. Checking for placeholders and listing axioms are necessary parts of an audit, but both can miss an invalid inference accepted by the original kernel. The following assessment compares the tagged sources with the published fixes. It does not assume that every later report applies to every older release.

| Issue | Evidence relevant to this project |
| --- | --- |
| Free variables in opaque declarations | The [4.19 opaque path](https://github.com/leanprover/lean4/blob/v4.19.0/src/kernel/environment.cpp#L195-L205) lacks the separate check present on the adjacent theorem path. [4.32.1](https://lean-lang.org/doc/reference/latest/releases/v4.32.1/) describes the fix and the distinction between in-process checking and export. The writer cannot encode free variables or metavariables. |
| Parameters of nested inductives | The [4.19 kernel](https://github.com/leanprover/lean4/blob/v4.19.0/src/kernel/inductive.cpp#L1047-L1098) transforms nested types via auxiliary declarations. [PR 14577](https://github.com/leanprover/lean4/pull/14577) added a missing check of arguments discarded by that transformation. The [4.32.2 notice](https://lean-lang.org/doc/reference/latest/releases/v4.32.2/) explains why export alone is insufficient. This is a reason to recheck the dependency closure, including inductives. |
| Universe normalization and proposition tests | The [old proposition test](https://github.com/leanprover/lean4/blob/v4.19.0/src/kernel/type_checker.cpp#L326-L329) compares to a literal proposition sort. The [4.33.0 notes](https://lean-lang.org/doc/reference/latest/releases/v4.33.0/) discuss universe normalization. Follow-up checks of sorts are described in the [kernel postmortem](https://leodemoura.github.io/blog/2026-8-24-postmortem-for-the-kernel-soundness-bug-hunt/). Those follow-ups concern evolving code paths. |
| Caching of definitional equality | The [old kernel stores equivalences](https://github.com/leanprover/lean4/blob/v4.19.0/src/kernel/type_checker.cpp#L1064-L1077). [PR 14806](https://github.com/leanprover/lean4/pull/14806) changed how comparisons are cached. The independent Rust implementation gives a check outside that C++ implementation. |
| Runtime and very large terms | [4.33.1](https://lean-lang.org/doc/reference/latest/releases/v4.33.1/), [4.34.0](https://lean-lang.org/doc/reference/latest/releases/v4.34.0/) and [4.34.1](https://lean-lang.org/doc/reference/latest/releases/v4.34.1/) document additional fixes involving reference counts and bounds. We have no evidence that these conditions occurred in this build. |

The [kernel postmortem](https://leodemoura.github.io/blog/2026-8-24-postmortem-for-the-kernel-soundness-bug-hunt/) also explains why the two checks complement one another. In the tests reported there, Nanoda rejected a case involving names of generated nested types, addressed in [PR 14616](https://github.com/leanprover/lean4/pull/14616). It accepted an invalid example involving classification of propositions. Lean fixed that issue in [PR 14807](https://github.com/leanprover/lean4/pull/14807) and [PR 14843](https://github.com/leanprover/lean4/pull/14843). These observations concern the checkers at the time of that investigation. They motivate using both the independent implementation and the later Lean kernel on the entire dependency closure.

## Limits of the evidence

The result concerns validity of the exported mathematical terms. The project sources still elaborate with 4.19. The newer check does not build those sources against a different mathlib. The two checkers share the file, the original export path, hardware and the intended statement. Passing both gives no automatic guarantee that the printed theorem describes the intended physical system or that every step of the exposition matches the checked terms. Inspect the statement, the definitions and the model correspondence separately. This procedure uses local trusted sources and ordinary processes. See Lean's [guidance on validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) for the different setting of untrusted submissions.
