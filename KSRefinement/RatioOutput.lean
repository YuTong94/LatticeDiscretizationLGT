import KSRefinement.RatioPositive

/-!
# A simultaneous weighted output at all degrees and group sizes

The tensor estimates give an open interval of admissible positive
weights. All orders and all the finitely many group sizes can use a
common weight.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Decay

open Cover Rooted Iteration Envelope
variable {μ : ℝ}

structure ComparedOutput (hμ : 0 < μ) (q : ℝ) (w : ℕ → Jets) : Prop where
  canonical : ∀ m d, Axial.Canonical (w m d)
  compared : ∀ d, MeshRate S q (fun m => w m d)
  represents : ∀ m, Q.stationaryAssignment.Represents hμ m (w m)
  color : ∀ m, ColorInvariant S.μ (A.atRatio m) → ColorInvariant μ (w m)
  test : ∀ m (d : Degree 5) (x : LogField), LocalField x →
    Tendsto (fun i => (d.k.factorial:ℝ)⁻¹ *
      iteratedFDeriv ℝ d.k (Q.stationaryAssignment.approximant m d.ell i) 0 (fun _ => x))
      atTop (𝓝 (form hμ 0 Cover.radius d.k (w m d) (fun _ => x)))

theorem compared_output (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hp : S.Allows p) (hq : 0 < q) (hl : q < p) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ hμ : 0 < μ, ∃ w, Q.ComparedOutput hμ q w := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,hb⟩ := Q.periodic_derivatives hA 14
  obtain ⟨a,ht⟩ := H.taylor_decay hs hu hb
  have hh (d : Degree 5) : ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ hm : μ < a.rate,
      MeshRate S q (fun m => ht.extract hm m d) := by
    obtain ⟨η,hη,he⟩ := Q.output_array_rate hA ha h hp ht d hq hl
    filter_upwards [Ioo_mem_nhdsGT hη] with μ hμ
    exact fun hm => he μ hm hμ.2
  filter_upwards [Ioo_mem_nhdsGT a.pos,eventually_all.mpr hh] with μ hm he
  intro hμ
  refine ⟨ht.extract hm.2,ht.canonical hm.2,fun d => he d hm.2,ht.represents hm.2 hμ,?_,?_⟩
  · exact fun m hc => H.represents_color hs hu hb hc (ht.represents hm.2 hμ m)
  exact fun m d _ hx => H.periodic_test hs hu hb (ht.represents hm.2 hμ m) d hx


theorem charts_compared (hA : A.Regular) (h : A.ComparedAt p)
    (hp : S.Allows p) (hq : 0 < q) (hl : q < p) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ k ≤ S.k, ∀ hμ : 0 < μ, ∃ w,
      (charts A hA k).ComparedOutput hμ q w := by
  change ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ k ∈ Set.Iic S.k, ∀ hμ : 0 < μ, ∃ w,
    (charts A hA k).ComparedOutput hμ q w
  rw [eventually_all_finite (Set.finite_Iic S.k)]
  exact fun k _ => (charts A hA k).compared_output hA (charts_adequate A hA k) h hp hq hl

end KS.Tile.ShellChart
