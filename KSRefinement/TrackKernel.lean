import KSRefinement.TrackTrace

/-!
# Period-uniform physical kernel expansion through fourth order

Use the exact heat kernel at physical time a times the aspect.
The comparison is pointwise at every endpoint pair in a fixed
neighborhood. It is independent of Taylor identification.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian.Poly
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a u d C A δ r : ℝ}

theorem kernel_profile (hg : 0 < G) (ha : 0 < a) (hu : 0 < u)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hd : 0 < δ) (hw : 16*u^2 ≤ δ)
    (hτ : G*(a*u) ≤ 1) (hr : 2*(G*(a*u)) ≤ r)
    {P : SlabKernel N} (h : SlabTest G a u r C A δ r P)
    (K : Hamiltonian.Heat N G a) (U V : Config N)
    (hv : ∀ x i, Micro.localCost U V x i < r) :
    Profile (2*N^2) (G*a) u (profileCost G C A δ) δ (K.kernel (a*u) U V) (P U V) := by
  let B := (family N hg a).some
  have ht := mul_pos ha hu
  rw [K.unique B.heat hg ht]
  obtain ⟨H⟩ := h _ _ hv
  change Profile _ _ _ _ _ (B.k (a*u) U V) _
  rw [B.symmetric ht]
  exact B.fifth_profile ha ht rfl hC hA hd hw hτ hr H

theorem short_kernel (G : ℝ) (hg : 0 < G) :
    ∃ d c r ε C : ℝ, LinkBox d ∧ 0 < c ∧ 0 < r ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (a u : ℝ), 0 < a → 0 < u → u ≤ c → G*(a*u) ≤ ε →
    ∀ (K : Hamiltonian.Heat N G a) (U V : Config N), (∀ x i, Micro.localCost U V x i < r) →
    |log (K.kernel (a*u) U V) - log (WKB.Fields.kernel d G a u fields U V)| ≤
      C * (2*(N:ℝ)^2) * (G*(a*u))^5 := by
  obtain ⟨d,D,hb,hD,ht⟩ := uniform_test
  obtain ⟨b,r,δ,w⟩ := Collar.choose hb.pos
  obtain ⟨L,hL,hl⟩ := Collar.bound b
  let A := Collar.price G L (6*D) δ
  let B := Slab.residualConstant 4 (WKB.loss D)
  have hA : 0 ≤ A := Collar.price_nonneg hg hL (by positivity) w.loss
  have hB : 0 ≤ B := by
    have := WKB.loss_nonneg hD
    unfold B Slab.residualConstant
    positivity
  have hδ := w.loss
  have hR := w.radius
  have hρ := radius_pos
  let c := min radius (min 1 (δ / (2*(16+D))))
  let ε := min 1 (min (r/2) (δ/(2*(1+5*D))))
  let C := profileCost G B A δ
  have hC : 0 ≤ C := profileCost_nonneg hg hB hA hδ
  refine ⟨d,c,r,ε,2*C*(1+120/δ^5),hb,by unfold c; positivity,hR,by unfold ε; positivity,
    by positivity,?_⟩
  intro N _ a u ha hu hc he K U V hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hu' : u^2 ≤ u := by nlinarith only [hu,h₃]
  have hx := (le_div_iff₀ (by positivity : 0 < 2*(16+D))).mp h₄
  have hw : 16*u^2 ≤ δ := by linarith only [hu',hx,hu,mul_nonneg hu.le hD]
  obtain ⟨hz,hz'⟩ := le_min_iff.mp he
  obtain ⟨hr,hy⟩ := le_min_iff.mp hz'
  have hy' := (le_div_iff₀ (by positivity : 0 < 2*(1+5*D))).mp hy
  have hs : D*u^2 + 5*D*(G*(a*u)) ≤ δ := by
    linarith only [mul_le_mul_of_nonneg_left hu' hD,hx,hu,hy',show 0 < G*(a*u) by positivity]
  have hk := WKB.Fields.test (P := fields (N := N)) hb w hg ha hD hL hl hz hs
    (fun U => ⟨_,_,ht N U u h₁⟩)
  have hh := kernel_profile hg ha hu hB hA hδ hw hz (by linarith only [hr] : 2*(G*(a*u)) ≤ r)
    hk K U V hv
  have hc' := hh.log_bound hC (by positivity)
  rw [mul_assoc G a u] at hc'
  push_cast at hc'
  refine hc'.trans ?_
  change 2*C * (2*(N:ℝ)^2) * _ ≤ _
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (exit_tail (by positivity : 0 < G*(a*u)) hδ))
    (by positivity : 0 ≤ 2*C*(2*(N:ℝ)^2))).trans_eq (by ring)

end KS.Microscopic.Path
