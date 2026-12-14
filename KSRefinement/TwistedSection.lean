import KSRefinement.ConstraintCovariance

/-!
# A local section transported by the coarse field

Each fine output uses the cell of its tail as root. Transport all
inputs to that common frame before applying the scalar lift. This rule
descends to the torus, even if a frame trivializing a flat connection
does not.
-/
noncomputable section
namespace KS.Flat
open Stencil Cover Axial Cube Wilson

def vectorize (f : Cochain → ℝ) (Y : Coordinates) : Color := fun i => f (fun a => Y a i)

theorem vectorize_linear {f : Cochain → ℝ} (h : Form Edge f) (L : Color →ₗ[ℝ] Color)
    (Y : Coordinates) : vectorize f (L ∘ Y) = L (vectorize f Y) := by
  induction h with
  | zero => exact (map_zero L).symm
  | read => rfl
  | @add f g _ _ a b =>
    change vectorize f (L ∘ Y) + vectorize g (L ∘ Y) = L (vectorize f Y + vectorize g Y)
    rw [map_add,a,b]
  | @mul c f _ a =>
    change c • vectorize f (L ∘ Y) = L (c • vectorize f Y)
    rw [map_smul,a]

def gather (z : Site) (B : Links) (Y : Coordinates) : Coordinates :=
  fun a => Cube.transport (Axial.path z B (a.1-z)) (Y a)

def twisted (k : ℕ) (B : Links) (Y : Coordinates) : Coordinates := fun e =>
  vectorize (fun A => sectionMap k A e) (gather (cell (2^k) e.1) B Y)

def direct (k : ℕ) (Y : Coordinates) : Coordinates := fun e =>
  vectorize (fun A => sectionMap k A e) Y

theorem twisted_tree (k : ℕ) (B : Links) (Y : Coordinates) (e : Edge)
    (h : Tree (2^k) e) : twisted k B Y e = 0 :=
  funext fun _ => section_tree k _ e h

theorem twisted_linear (k : ℕ) (B : Links) : IsLinearMap ℝ (twisted k B) := by
  constructor
  · intro x y
    funext e i
    have he (z) : gather z B (x+y) = gather z B x + gather z B y :=
      funext fun a => (transport_linear _).map_add _ _
    simp only [twisted,vectorize,he,Pi.add_apply]
    exact (section_rows k e).plus _ _
  intro t x
  funext e i
  have he (z) : gather z B (t • x) = t • gather z B x :=
    funext fun a => (transport_linear _).map_smul _ _
  simp only [twisted,vectorize,he,Pi.smul_apply,smul_eq_mul]
  exact (section_rows k e).scale t _

theorem twisted_continuous (k : ℕ) :
    Continuous (fun p : Links × Coordinates => twisted k p.1 p.2) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  refine (section_rows k e).cont.comp ?_
  apply continuous_pi
  intro a
  let z := cell (2^k) e.1
  have hc : Continuous (fun p : Links × Coordinates => (Axial.path z p.1 (a.1-z),p.2 a)) :=
    ((path_continuous z (a.1-z)).comp continuous_fst).prodMk ((continuous_apply a).comp continuous_snd)
  have hd := Cube.transport_continuous.comp hc
  have hg := (continuous_apply (π := fun _ : Fin 3 => ℝ) i).comp hd
  simp only [Function.comp_def] at hg
  exact hg

theorem twisted_move (k : ℕ) (v : Site) (B : Links) (Y : Coordinates) :
    twisted k (Binary.translate v B) (moveBy v Y) =
      moveBy ((2^k:ℕ) • v) (twisted k B Y) := by
  have he (z : Site) : gather z (Binary.translate v B) (moveBy v Y) =
      moveBy v (gather (v+z) B Y) := by
    funext ⟨x,i⟩
    simp only [gather,moveBy,Binary.translate_path,shift_apply,add_sub_add_left_eq_sub]
  funext ⟨x,j⟩ i
  simp only [twisted,vectorize,moveBy,shift_apply,cell_add (by positivity : 0 < (2:ℕ)^k)]
  exact (congrArg (fun A => sectionMap k (fun a => A a i) (x,j)) (he (cell (2^k) x))).trans
    (congrFun (section_shift k v (fun a => gather (v+cell (2^k) x) B Y a i)) (x,j))

theorem twisted_pure {g : Frame} {B : Links} (h : Axial.gauge g B = 1)
    (k : ℕ) (Y : Coordinates) :
    action (g ∘ cell (2^k)) (twisted k B Y) = direct k (action g Y) := by
  have he (z : Site) : gather z B Y = (transportL (g z)⁻¹) ∘ action g Y := by
    funext a
    rw [gather,path_pure h,transport_mul]
    rfl
  funext e
  rw [action,twisted,he,vectorize_linear (section_rows k e)]
  exact transport_right _ _

end KS.Flat
