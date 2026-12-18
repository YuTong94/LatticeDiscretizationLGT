import KSRefinement.GaugeSkeleton
import KSRefinement.GridEnergy
import KSRefinement.TorusCongruence

/-!
# Pasting periodic gauges across the skeleton

Choose one extension function for all translated data. The interior
of a minimal cell is filled in one step. The values on its boundary
are inherited unchanged from lower-dimensional cells.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}
open Grid Binary
variable {N T k : ℕ} {U : Links} {g : Frame} {F : Fill}

def view (z : Site) (g : Frame) : Frame := fun x => g (z+x)

theorem gauge_view (g : Frame) (U : Links) (a x : Site) (i : Fin 3) :
    Axial.gauge (view a g) (translate a U) (x,i) = Axial.gauge g U (a+x,i) := by
  simp only [Axial.gauge,view,translate,shift_apply,shift_step]

def Fills (s δ A B : ℝ) (F : Fill) : Prop :=
  ∀ b U g, Shape s b → Axial.Regular δ U → Small g U (rim b) (A/s) →
    Set.EqOn g (F b U g) (rim b) ∧ Small (F b U g) U (Set.Icc 0 b) (B/s)

abbrev Sides := Fin 3 → ℕ

def congruent (p : Sides) (x y : Site) := ∀ i, (p i:ℤ) ∣ x i - y i

def Wrapped (p : Sides) (U : Links) :=
  ∀ x y, congruent p x y → ∀ i, U (x,i) = U (y,i)

def Cyclic (p : Sides) (g : Frame) :=
  ∀ x y, congruent p x y → g x = g y

namespace Tiling

variable {D : Tiling} {p : Sides}

def Periodic (D : Tiling) (p : Sides) := ∀ i, (D.row i).P = p i
def Uniform (D : Tiling) (s : ℝ) := ∀ i, ((D.row i).ℓ:ℝ) = s

def skeleton (D : Tiling) (k : ℕ) : Set Site := {x | D.dim x ≤ k}

def localGauge (D : Tiling) (F : Fill) (U : Links) (g : Frame) (x : Site) :=
  F (D.span x) (translate (D.origin x) U) (view (D.origin x) g)

def advance (D : Tiling) (k : ℕ) (F : Fill) (U : Links) (g : Frame) : Frame :=
  fun x => if D.dim x = k+1 then D.localGauge F U g x (D.offset x) else g x

theorem Periodic.coords (hp : D.Periodic p) (he : congruent p x y) :
    D.offset x = D.offset y ∧ D.span x = D.span y ∧
      congruent p (D.origin x) (D.origin y) := by
  have hv (i : Fin 3) : D.offset x i = D.offset y i ∧ D.span x i = D.span y i :=
    (D.row i).mod_eq (x i) (by rw [hp i]; exact he i)
  have ho := funext fun i => (hv i).1
  exact ⟨ho,funext fun i => (hv i).2,by
    intro i
    rw [origin,origin,ho,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
    exact he i⟩

theorem Periodic.advance_period (hp : D.Periodic p) (hu : Wrapped p U) (hg : Cyclic p g)
    (k : ℕ) (F : Fill) : Cyclic p (D.advance k F U g) := by
  intro x y he
  obtain ⟨ho,hs,hb⟩ := hp.coords he
  have hh (z) : congruent p (D.origin x + z) (D.origin y + z) := by
    intro i
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]
    exact hb i
  have hv : view (D.origin x) g = view (D.origin y) g := funext fun z => hg _ _ (hh z)
  have ht : translate (D.origin x) U = translate (D.origin y) U := by
    funext e
    exact hu _ _ (hh e.1) e.2
  simp only [advance,localGauge,D.dim_eq hs,hs,ht,hv,ho,hg _ _ he]

theorem preserved (hx : x ∈ D.skeleton k) :
    D.advance k F U g x = g x := by
  change D.dim x ≤ k at hx
  rw [advance,ite_eq_right (by omega)]

theorem fill_at (hF : Fills s δ A B F) (hd : D.Uniform s) (hu : Axial.Regular δ U)
    (hg : Small g U (D.skeleton k) (A/s)) (hz : D.dim z = k+1) :
    Set.EqOn (view (D.origin z) (D.advance k F U g)) (D.localGauge F U g z)
      (Set.Icc 0 (D.span z)) ∧
    Small (D.localGauge F U g z) (translate (D.origin z) U) (Set.Icc 0 (D.span z)) (B/s) := by
  have hr (x) (hx : x ∈ rim (D.span z)) : D.origin z + x ∈ D.skeleton k := by
    have h := D.dim_rim hx
    exact Nat.le_of_lt_succ (hz ▸ h : D.dim (D.origin z + x) < k+1)
  have hU : Axial.Regular δ (translate (D.origin z) U) := by
    intro x i j
    rw [translate_face]
    exact hu _ _ _
  have hG : Small (view (D.origin z) g) (translate (D.origin z) U) (rim (D.span z)) (A/s) := by
    intro x hx i hy
    rw [gauge_view]
    exact hg _ (hr x hx) i (by rw [← shift_step]; exact hr _ hy)
  obtain ⟨h₁,h₂⟩ := hF _ _ _ (D.shape hd z) hU hG
  refine ⟨fun x hx => ?_,h₂⟩
  by_cases hh : x ∈ rim (D.span z)
  · rw [view,preserved (hr x hh)]
    exact h₁ hh
  obtain ⟨ho,ho',hs⟩ := D.interior hx hh
  simp only [view,advance,D.dim_eq hs,hz,ite_true,localGauge,hs,ho,ho']

theorem advance_small (hF : Fills s δ A B F) (hd : D.Uniform s) (hu : Axial.Regular δ U)
    (hg : Small g U (D.skeleton k) (A/s)) (hs : 0 < s) (hab : A ≤ B) :
    Small (D.advance k F U g) U (D.skeleton (k+1)) (B/s) := by
  intro x hx i hy
  change D.dim x ≤ k+1 at hx
  change D.dim (step x i) ≤ k+1 at hy
  obtain ⟨z,hz,_,y,hl,hh,he⟩ := D.contains_edge x i
  have hz' : D.dim z ≤ k+1 := by rcases hz with rfl|rfl <;> assumption
  have hxy : D.origin z + step y i = step x i := by rw [shift_step,he]
  rcases hz'.eq_or_lt with h|h
  · obtain ⟨heq,hc⟩ := fill_at hF hd hu hg h
    have hb := hc y hl i hh
    simp only [Axial.gauge,← heq hl,← heq hh,view,hxy,he,translate,shift_apply] at hb
    exact hb
  have hlow (a) (ha : a ∈ Set.Icc 0 (D.span z)) : D.origin z + a ∈ D.skeleton k := by
    apply Nat.le_of_lt_succ
    by_cases hr : a ∈ rim (D.span z)
    · exact (D.dim_rim hr).trans h
    rwa [D.dim_eq (D.interior ha hr).2.2]
  have h₁ : x ∈ D.skeleton k := he ▸ hlow y hl
  have h₂ : step x i ∈ D.skeleton k := hxy ▸ hlow _ hh
  simp only [Axial.gauge,preserved h₁,preserved h₂]
  exact (hg _ h₁ _ h₂).trans (div_le_div_of_nonneg_right hab hs.le)

end Tiling
end KS.Gauge
