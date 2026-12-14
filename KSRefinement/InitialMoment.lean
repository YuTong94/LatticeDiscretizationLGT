import KSRefinement.SlabMoment
import KSRefinement.ExactBoard

/-!
# The microscopic moment of §6.3, simultaneously on every refinement

Both constants are chosen before the refinement level. There is no
restriction to a regular event and no divisibility condition here.
-/

noncomputable section
namespace KS.Model
open Hamiltonian Grid Tile Real Micro MeasureTheory

variable {N : ℕ} [NeZero N] (M : Model N) (T : ℕ) [NeZero T]

def timeScale := M.β * N / T

theorem timeScale_pos : 0 < M.timeScale T :=
  div_pos (mul_pos M.beta_pos (Nat.cast_pos.mpr (NeZero.pos N))) (Nat.cast_pos.mpr (NeZero.pos T))

theorem spatial_scale (n : ℕ) : M.a₀/2^n = M.L / ((N*2^n:ℕ):ℝ) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [(div_eq_iff M.spacing_pos.ne').mp M.grid,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem temporal_scale (n : ℕ) : M.β / ((T*2^n:ℕ):ℝ) = M.timeScale T / ((N*2^n:ℕ):ℝ) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold timeScale
  push_cast
  field_simp
  ring

structure Initial (r C : ℝ) : Prop where
  hr : 0 < r
  he : 0 < C
  bound : ∀ n : ℕ,
    (∫ U, exp (r * ((N*2^n:ℕ):ℝ) * W U) ∂((M.lattice T).laws n).μ) ≤
      exp (C * (((N*2^n) * (N*2^n) * (T*2^n):ℕ):ℝ) * log (2+((N*2^n:ℕ):ℝ)))

theorem microscopic : ∃ r C : ℝ, M.Initial T r C := by
  obtain ⟨D,hD,h⟩ := slab_moment M.coupling_pos M.length_pos (M.timeScale_pos T)
  let r := rate M.G M.L (M.timeScale T)
  refine ⟨r,2*D,rate_pos M.coupling_pos M.length_pos (M.timeScale_pos T),by positivity,fun n => ?_⟩
  have h₁ {a t : ℝ} (ha : a = M.L / ((N*2^n:ℕ):ℝ)) (ht : t = M.timeScale T / ((N*2^n:ℕ):ℝ))
      (K : Heat (N*2^n) M.G a) :
      (∫ U, exp (r * ((N*2^n:ℕ):ℝ) * W U) ∂slabMeasure (T*2^n) (K.kernel t)) ≤
        exp (((T*2^n:ℕ):ℝ) * fee D (N*2^n)) := by
    subst a t
    exact h _ _ K
  refine (h₁ (M.spatial_scale n) (M.temporal_scale T n) (M.heat n)).trans_eq ?_
  rw [fee,edges_card]
  congr 1
  push_cast
  ring

variable {M T} {r C : ℝ}

def Initial.budget (h : M.Initial T r C) (D : ℕ) {c : ℝ} (hc : 0 < c) : Budget :=
  ⟨D,r,C,c,h.hr,h.he,hc⟩

theorem Initial.start (h : M.Initial T r C) (D : ℕ) {c : ℝ} (hc : 0 < c) {n : ℕ}
    (L : Layout N T) (he : L.i = n) :
    L.Moment ((M.lattice T).laws n).μ (h.budget D hc) Set.univ := by
  subst n
  rw [Layout.Moment,Measure.restrict_univ]
  simp only [Layout.E,Binary.endpoint_refl,Layout.side,Budget.Payment,budget]
  have hb := h.bound L.i
  rw [L.vertices] at hb
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hb

end KS.Model
