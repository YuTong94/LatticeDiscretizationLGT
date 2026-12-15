import KSRefinement.SpatialPrepared

/-!
# Signed differences and translations for spatial fields
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Wilson Finset
variable {f g : Data N} {a : Vertex N} {L C : ℝ}

def shift (a : Vertex N) := each (move a)

def Slope (f : Data N) (A : ℝ) : Prop := ∀ a, step a → ‖D a f‖ ≤ A

theorem Slope.nonneg (h : Slope f A) : 0 ≤ A :=
  (norm_nonneg _).trans (h _ (step_axis 0))

theorem Slope.mono (h : Slope f A) (hAB : A ≤ B) : Slope f B :=
  fun _ ha => (h _ ha).trans hAB

theorem Slope.component (h : Slope f A) (i : Component) : Gradient (f i) A :=
  fun a ha => (norm_le_pi_norm (D a f) i).trans (h a ha)

theorem Slope.add (h : Slope f A) (h' : Slope g B) : Slope (f+g) (A+B) := by
  intro a ha
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (h a ha) (h' a ha))

theorem Slope.sub (h : Slope f A) (h' : Slope g B) : Slope (f-g) (A+B) := by
  intro a ha
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (h a ha) (h' a ha))

theorem at_le (f : Data N) (i : Component) (x : Vertex N) : ‖f i x‖ ≤ ‖f‖ :=
  (norm_le_pi_norm (f i) x).trans (norm_le_pi_norm _ _)

theorem data_le (h : 0 ≤ A) (hb : ∀ i x, ‖f i x‖ ≤ A) : ‖f‖ ≤ A :=
  (pi_norm_le_iff_of_nonneg h).mpr fun i => (pi_norm_le_iff_of_nonneg h).mpr (hb i)

theorem shift_apply (a : Vertex N) (f : Data N) (i : Component) (x : Vertex N) :
    shift a f i x = f i (x+a) := rfl

theorem shift_norm (a : Vertex N) (f : Data N) : ‖shift a f‖ ≤ ‖f‖ :=
  data_le (norm_nonneg f) fun i x => at_le f i (x+a)

theorem D_apply (a : Vertex N) (f : Data N) (i : Component) (x : Vertex N) :
    D a f i x = (N:ℝ) * (f i (x+a) - f i x) := diff_apply _ _ _

theorem D_shift (a : Vertex N) (f : Data N) : D a f = (N:ℝ) • (shift a f - f) := rfl

theorem D_difference (a : Vertex N) (f : Data N) : shift a f - f = mesh N • D a f := by
  rw [D_shift,smul_smul,mesh,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_smul]

theorem D_shift_comm (a b : Vertex N) (f : Data N) : D a (shift b f) = shift b (D a f) := by
  ext i x
  rw [D_apply,shift_apply,shift_apply,shift_apply,D_apply,add_right_comm]

theorem D_comm (a b : Vertex N) (f : Data N) : D a (D b f) = D b (D a f) := by
  rw [D_shift b,map_smul,map_sub,D_shift_comm,D_shift b]

theorem D_heat (a : Vertex N) (f : Data N) (t : ℝ) : D a (P N t f) = P N t (D a f) := by
  funext i
  exact congrArg (fun L : Op N => L (f i)) ((heat_inv N t).diff_comm a).eq

theorem Slope.shift_sub (h : Slope f A) (ha : step a) : ‖shift a f - f‖ ≤ mesh N * A := by
  rw [D_difference,norm_smul,Real.norm_eq_abs,abs_of_pos (mesh_pos N)]
  exact mul_le_mul_of_nonneg_left (h _ ha) (mesh_pos N).le

theorem Slope.change (h : Slope f A) (ha : step a) (i : Component) (x : Vertex N) :
    ‖f i (x+a) - f i x‖ ≤ mesh N * A :=
  (at_le (shift a f - f) i x).trans (h.shift_sub ha)

theorem Slope.translate (h : Slope f A) (a : Vertex N) : Slope (shift a f) A := by
  intro b hb
  rw [D_shift_comm]
  exact (shift_norm ..).trans (h _ hb)

theorem Slope.compare (h : Slope f A) (hn : N = M*m) (ht : 0 ≤ t) :
    ‖sample M N m (P N t f) - P M t (sample M N m f)‖ ≤ comparisonCost * A * mesh M := by
  have := h.nonneg
  have := comparisonCost_pos
  have := mesh_pos M
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (h.component i).compare hn ht

theorem Slope.inverse (f : Data N) : Slope f (2*(N:ℝ)*‖f‖) := by
  intro a _
  rw [D_shift,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N)]
  have hs := (norm_sub_le (shift a f) f).trans (add_le_add (shift_norm a f) le_rfl)
  exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)).trans_eq (by ring)

end KS.SpatialFlow
