# Reuse of the Wilson Yang–Mills Lean sources

## What carries over

The KS calculation in §4.4 uses finite products of scalar Gaussian laws after the change of variables in (8). Arguments from three files in the October submission apply at this stage. They are marked in the source and rechecked against this project's versions of Lean and Mathlib. Each local declaration is in the `KS` namespace. No external `YM` theorem or compiled object is assumed.

| October source at the inspected revision | Local proof | Role in the KS calculation |
| --- | --- | --- |
| [`YM/Work/F05/PiDensity.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/F05/PiDensity.lean), `lprodFin`, `lprod`, `piDensity` | [`KS.ProductLaw.piDensity`](../KSRefinement/YMProductDensity.lean) | The product density identity holds also for σ-finite restricted measures. [`KS.Shell.law_density`](../KSRefinement/YMGaussian.lean) uses it to compute the density for independent coordinates of positive variance $t$. |
| [`YM/Primitives/CONNECTED_GAUSSIAN_CUMULANTS/Stein.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Primitives/CONNECTED_GAUSSIAN_CUMULANTS/Stein.lean), `plane`, `squares_deriv`, `skin_deriv`, `cash`, `weighted_stein` | [`KS.Shell.weighted_stein`](../KSRefinement/YMStein.lean) and [density calculus](../KSRefinement/YMGaussian.lean) | The proof uses real-valued tests, arbitrary positive variance, and the 4.19 Fréchet integration-by-parts lemma. [`KS.Shell.ibp`](../KSRefinement/ShellParts.lean) applies it to the product of the test and the exponential perturbation, giving (11). |
| [`YM/PertExtension/GaussianIBP.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PertExtension/GaussianIBP.lean), `GaussianScore.Law.product`, `diffSum`, `diffSum_on`, `recursion` | [`KS.Shell.Wick.recursion`](../KSRefinement/YMWick.lean) | Linear observations of independent coordinates use a finite product rule with one occurrence removed. The covariance of the observations may be singular. [`tilted_recursion`](../KSRefinement/TiltedWick.lean) includes the perturbation derivative, with integrability from the coordinate slope bound. |

The November version of `Stein.lean` is byte-identical. The change to `PiDensity.lean` updates the attribution comments. The November [expectation calculus](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/X/Gauss/Expect.lean) and its [Wick expansion for comparison](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RGComparison/Core16/Wick.lean) were also inspected. The older pairing recursion already provides the finite product argument needed here.

The upstream [challenge](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean) concerns the four-dimensional Wilson plaquette measure. Its [chart Jacobians](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/F05/Jacobian.lean), [Haar jets](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Primitives/HAAR_LOG_JETS/Differential.lean) and [Gaussian completion](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG08/Gaussian/Completion.lean) depend on its gauge, blocking and lattice definitions. The KS model uses a heat operator on two-dimensional spatial links, slab endpoints and a deterministic block map. The upstream continuum theorem and the [review group's acceptance checks](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/checks.md) establish no identification of these measures. The single-step estimates in [`KS.Tile.Rules`](../KSRefinement/SingleStep.lean) require a separate argument.

### Use in the physical proof

The transitive dependencies of [`KS.PhysicalParameters.theorem_P`](../KSRefinement/PhysicalTraceBounds.lean) include `KS.ProductLaw.piDensity`, `KS.Shell.law_density`, `KS.Shell.weighted_stein` and the product derivative lemmas in [YMWick](../KSRefinement/YMWick.lean). In particular the argument uses `KS.Shell.Wick.deriv_mean` in the proof of [`tilted_recursion`](../KSRefinement/TiltedWick.lean). The separate proof of [(T4)](Slice.md#the-full-shell-covariance-estimate-t4) uses the unperturbed `Wick.recursion` in [RouteCovariance](../KSRefinement/RouteCovariance.lean) to compute the mean and covariance of linear observations of one unrestricted Gaussian history. The [quadratic covariance calculation](../KSRefinement/QuadraticWick.lean) uses `ibp_free` and `Wick.recursion` for the two surviving pairings. The adapted proofs are compiled as local source files.

## Provenance and reproduction

| Repository | Commit | Entries in the supplied SHA-256 manifest |
| --- | --- | ---: |
| [October submission](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) | `3456e5e75cf8d4cd558955a5c7638fba2d68f464` | 9,507 |
| [November submission](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) | `c1bb5a5566b2bad9d593980d470439f815895317` | 37,673 |
| [Review and October source copy](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6) | `319ecd5274241200b27bb5b143a59133fd670ea6` | 9,507 in the embedded submission |

All three commit archives were downloaded outside the Lean project. The Git tree hashes reconstructed from their contents agreed with the trees recorded for the pinned commits. Every listed file passed its SHA-256 check. The two October source manifests agreed byte for byte.

[`third_party/check_ym.py`](../third_party/check_ym.py) records the tree IDs and the observed archive SHA-256 hashes. The Git trees are checked independently of the compression used for the tarballs. The checker uses the Python standard library, reads the archives in place and executes no code from the downloads. From the directory containing `lakefile.toml`, use Python 3.10 or newer.

```sh
python3 third_party/check_ym.py --fetch /tmp/ks-upstream
python3 third_party/check_ym.py /tmp/ks-upstream
```

The second command verifies cached archives offline. Source checks establish provenance. To verify the mathematics of the adaptations, run `bash verify.sh` in this project. It builds the library, checks the root imports, rejects placeholders and checks all local declarations against the allowed axioms. The submissions use Lean 4.32.0. Their full builds were outside this verification. The local build retains Lean 4.19.0, the existing Mathlib revision and the original Lake dependency list.

## Attribution

The adapted material is distributed under the [Apache License 2.0](../third_party/OpenAI-YM-20261028/LICENSE). The October project's [NOTICE](../third_party/OpenAI-YM-20261028/NOTICE) and [third-party attribution list](../third_party/OpenAI-YM-20261028/THIRD_PARTY.md) are preserved. The finite-product argument derives in part from Mathlib's `MeasureTheory/Integral/Pi.lean`, copyright © 2023 Xavier Roblot, under the [Mathlib license](../third_party/OpenAI-YM-20261028/third_party_licenses/Mathlib-LICENSE.txt). Each modified source names its upstream file and describes its changes.
