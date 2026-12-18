import KSRefinement.TreeSum

/-!
# From coarse curvature to fine curvature

The input field may be a periodic lift with nonzero flat holonomies.
After translating the root to the output cell, the tree bound uses only
its curl. All constants are independent of the period.
-/

noncomputable section
namespace KS.Cover
open Finset Rooted

variable {A B w : Field} {T : Edge → Edge → ℝ} {μ M L K b : ℝ}

theorem hasSum_curl (h : ∀ i, HasSum (fun e => T i e * A e) (B i)) (f : Face) :
    HasSum (fun e => circulation T f e * A e) (curl B f) := by
  rcases f with ⟨x,i,j⟩
  simpa only [circulation,curl,add_mul,sub_mul] using
    (((h (x,i)).add (h (step x i,j))).sub (h (step x j,i))).sub (h (x,j))

theorem GaugeRows.curl_closed (h : GaugeRows T) (f : Face) : ClosedRow (circulation T f) := by
  intro x
  obtain ⟨g,hg⟩ := h x
  simpa only [curl_grad] using
    hasSum_curl (T := T) (A := grad (spike x)) (B := grad g) hg f

theorem tree_curl_bound (hk : 0 ≤ K) (ha : ∀ f, |curl A f| ≤ K) (e : Edge) :
    |tree A e| ≤ 2 * edgeRadius e * K := by
  refine ((patch e).stokes A).trans
    ((sum_le_sum (g := fun _ => K) (fun _ _ => ha _)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (patch e).count) hk

theorem ClosedRow.bound (h : ClosedRow w) (hm : 0 < μ)
    (hw : Mass (fun e => weight μ edgeRadius e * |w e|) M)
    (hl : 0 ≤ L) (hb : ∀ i, |A i| ≤ L) (hk : 0 ≤ K) (ha : ∀ f, |curl A f| ≤ K)
    (hs : HasSum (fun e => w e * A e) b) :
    |b| ≤ (2 * μ⁻¹ * K) * M := by
  have ht : HasSum (fun e => w e * tree A e) b := by
    simpa only [tree,Pi.sub_apply,mul_sub,sub_zero] using
      hs.sub (h.kill_path hm hw.summable hl hb)
  have hmass := hw.scale (by positivity : 0 ≤ 2 * μ⁻¹ * K)
  rw [← ht.tsum_eq,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using ht.summable.abs)).trans
  refine (hmass.smaller (fun _ => norm_nonneg _) ?_).bound
  intro e
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left ((tree_curl_bound hk ha e).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (size_exp hm e.1) zero_le_two) hk)) (abs_nonneg (w e))).trans_eq ?_
  unfold edgeRadius weight
  ring

def shift (z : Site) : Edge ≃ Edge := (Equiv.addLeft z).prodCongr (Equiv.refl _)

theorem ClosedRow.translate (h : ClosedRow w) (z : Site) : ClosedRow (w ∘ shift z) := by
  intro x
  refine ((shift z).hasSum_iff.mpr (h (z+x))).congr_fun ?_
  rintro ⟨y,i⟩
  change w (z+y,i) * grad (spike x) (y,i) = w (z+y,i) * grad (spike (z+x)) (z+y,i)
  simp only [grad,spike,step,add_assoc,add_right_inj]
  rfl

theorem translate_curl (ha : ∀ f, |curl A f| ≤ K) (z : Site) (f : Face) :
    |curl (A ∘ shift z) f| ≤ K := by
  rcases f with ⟨x,i,j⟩
  have h := ha (z+x,i,j)
  have he (y : Site) (k : Fin 3) : shift z (y,k) = (z+y,k) := rfl
  simpa only [curl,Function.comp_def,he,step,add_assoc] using h

/-- A bound on the curl of the lifted field with no dependence on its flat part. -/
theorem curvature {n : ℕ} {u : Child n} {α C : ℝ}
    (h : GradientBound α C u T) (hc : 0 ≤ C) (hm : 0 < μ) (hg : μ < α)
    (ht : GaugeRows T) (hs : ∀ i, HasSum (fun e => T i e * A e) (B i))
    (hl : 0 ≤ L) (hb : ∀ i, |A i| ≤ L) (hk : 0 ≤ K) (ha : ∀ f, |curl A f| ≤ K) (f : Face) :
    |curl B f| ≤ (4 * μ⁻¹ * C * volume (α-μ)) * (n:ℝ)^(-2:ℝ) * K := by
  let z := ancestor u f.1
  have hmass := circulation_mass h hc hg f
  have ht' : Mass (fun e => weight μ edgeRadius e * |(circulation T f ∘ shift z) e|)
      (2*C*volume (α-μ)*(n:ℝ)^(-2:ℝ)) := by
    have hh := (shift z).hasSum_iff.mpr hmass.summable.hasSum
    have he (e : Edge) : distTo u f (shift z e) = edgeRadius e := by
      change size (z + e.1 - z) = size e.1
      rw [add_sub_cancel_left]
    simp only [Function.comp_def,weight,he] at hh
    exact ⟨fun _ => mul_nonneg (weight_pos _ _ _).le (abs_nonneg _),
      hh.summable,hh.tsum_eq.trans_le hmass.bound⟩
  have hu := ((ht.curl_closed f).translate z).bound hm ht' hl
    (A := A ∘ shift z) (fun e => hb (shift z e)) hk (translate_curl ha z)
    ((shift z).hasSum_iff.mpr (hasSum_curl hs f))
  exact hu.trans_eq (by ring)

end KS.Cover
