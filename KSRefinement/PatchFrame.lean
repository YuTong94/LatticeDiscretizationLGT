import KSRefinement.RootLocality
import KSRefinement.PureGaugeGap

/-!
# Periodic approximations by a pure gauge on a prescribed box

A shortest signed representative is used only for a fixed patch. Once
the side counts are large enough for that patch, both endpoints of
each of its edges have consistent representatives.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Grid Decay
open Wilson (SU2)
open scoped Classical

variable {N T : ℕ} [NeZero N] [NeZero T] {K : ℕ} {δ : ℝ}

def signedSite (a : Point N T) : Site :=
  point a.1.valMinAbs a.2.1.valMinAbs a.2.2.valMinAbs

omit [NeZero N] [NeZero T] in
theorem project_signed (a : Point N T) : project N T (signedSite a) = a := by
  change ((a.1.valMinAbs : ZMod T), (a.2.1.valMinAbs : ZMod N), (a.2.2.valMinAbs : ZMod N)) = _
  simp only [ZMod.coe_valMinAbs]

theorem signed_small {x : Site} (hN : 2*K < N) (hT : 2*K < T) (hx : size x ≤ K) :
    signedSite (project N T x) = x := by
  have he (i : Fin 3) (n : ℕ) [NeZero n] (hn : 2*K < n) :
      (x i : ZMod n).valMinAbs = x i := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    have hh := (coord_le x i).trans hx
    exact ⟨rfl,by omega,by omega⟩
  simp only [signedSite,project,he _ T hT,he _ N hN,point_eta]

omit [NeZero N] [NeZero T] in
theorem signed_size {x y : Point N T} (h : dist (position x) (position y) < K) :
    size (signedSite (x-y)) ≤ K := by
  change max (cyclic x.1 y.1) (max (cyclic x.2.1 y.2.1) (cyclic x.2.2 y.2.2)) < K at h
  obtain ⟨h₀,h⟩ := max_lt_iff.mp h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  exact point_le (Nat.cast_le.mp h₀.le) (Nat.cast_le.mp h₁.le) (Nat.cast_le.mp h₂.le)

theorem signed_step {x y : Point N T} (hN : 2*(K+1) < N) (hT : 2*(K+1) < T)
    (h : dist (position x) (position y) < K) (i : Fin 3) :
    signedSite (x+direction N T i-y) = step (signedSite (x-y)) i := by
  have he := signed_small hN hT ((Axial.step_size _ i).trans
    (Nat.add_le_add_right (signed_size h) 1))
  rwa [project_step,project_signed,sub_add_eq_add_sub] at he

def patchFrame (z : Point N T) (B : Links) : Frame :=
  fun x => (path (site z) B (signedSite (project N T x - z)))⁻¹

omit [NeZero N] [NeZero T] in
theorem patch_period (z : Point N T) (B : Links) : Grid.Period N T (patchFrame z B) := by
  intro x y he
  simp only [patchFrame,he]

private theorem gap_tree_ratio (p q x : SU2) :
    gap (p⁻¹ * q * x⁻¹) = gap (p * x * q⁻¹) := by
  rw [← gap_inv,← gap_conj p]
  congr 1
  group

theorem patch_gap {z : Point N T} {B : Links} (hp : Repeats N T B) (x : Site) (i : Fin 3)
    (hN : 2*(K+1) < N) (hT : 2*(K+1) < T)
    (h : dist (position (project N T x)) (position z) < K) :
    gap (Axial.gauge (patchFrame z B) 1 (x,i) * (B (x,i))⁻¹) =
      gap (loop (site z) B (signedSite (project N T x-z),i)) := by
  let v := signedSite (project N T x-z)
  have he : B (shift (site z) (v,i)) = B (x,i) := by
    apply hp
    change project N T (site z+v) = _
    rw [project_add,project_site,show project N T v = project N T x - z from project_signed _,
      add_sub_cancel]
  have hy : patchFrame z B (step x i) = (path (site z) B (step v i))⁻¹ := by
    rw [patchFrame,project_step,signed_step hN hT h]
  have hx : patchFrame z B x = (path (site z) B v)⁻¹ := rfl
  simp only [Axial.gauge,Pi.one_apply,hx,hy,inv_inv,mul_one,loop]
  rw [he]
  simpa only [v] using gap_tree_ratio (path (site z) B v) (path (site z) B (step v i)) (B (x,i))

theorem patch_near {R u : ℝ} {B : Links} (hp : Repeats N T B)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hN : 2*(K+1) < N) (hT : 2*(K+1) < T) (hr : R ≤ K) (hu : 2*K*δ ≤ u)
    (z : Point N T) :
    NearAt (position z) R u B (Axial.gauge (patchFrame z B) 1) := by
  rintro ⟨x,i⟩ h
  have hx := h.trans_le hr
  rw [patch_gap hp x i hN hT hx]
  exact (hb.tree hd (site z) _).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (signed_size hx)) zero_le_two) hd).trans hu)

end KS.Flat
