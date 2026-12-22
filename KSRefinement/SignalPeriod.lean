import KSRefinement.SignalEquation

/-!
# Periodicity of the microscopic slab fields

The summation convention uses one copy of each residue, with the
zeroth direction denoting time.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Edge Field step shift)
open Grid (Point project project_add project_sub project_site)
open Fiber (Dir)
open Finset

def Recurrent {X : Type} (N T : ℕ) (f : Site → X) :=
  ∀ ⦃x y : Site⦄, project N T x = project N T y → f x = f y

variable {N T M : ℕ} {c : ℝ} {A : Field} {X : Type} {f : Site → X}

theorem Recurrent.of_cells (hM : 0 < M)
    (h : ∀ z, project N T z = 0 → ∀ x, f (M • z + x) = f x) :
    Recurrent (N*M) (T*M) f := by
  intro x y he
  obtain ⟨ha,ho⟩ := Cube.split hM he
  have hx : M • (Cover.cell M x - Cover.cell M y) + y = x := by
    rw [smul_sub,← Cube.origin,← Cube.origin,sub_add_eq_add_sub,add_sub_assoc,
      Cube.residue,← ho,Cube.origin_add]
  exact hx ▸ h (Cover.cell M x - Cover.cell M y) (by rw [project_sub,ha,sub_self]) y

theorem Recurrent.sample [NeZero N] [NeZero T] (h : Recurrent N T f) (x : Site) :
    f (Grid.site (project N T x)) = f x := h (project_site _)

theorem Recurrent.forward (h : Recurrent N T f) (i : Dir) :
    Recurrent N T (fun x => f (step x i)) := by
  intro x y he
  exact h (by rw [Grid.project_step,he,Grid.project_step])

theorem Recurrent.backward (h : Recurrent N T f) (i : Dir) :
    Recurrent N T (fun x => f (back x i)) := by
  intro x y he
  exact h (by rw [back,project_sub,he,back,project_sub])

theorem signal_periodic (hc : Short c) (hM : 0 < M) (ha : Flat.Periodic N T A) :
    Recurrent (N*M) (T*M) (signal M c A) := by
  apply Recurrent.of_cells hM
  intro z hz x
  funext i
  rw [signal_move M hc hM]
  have he : A ∘ shift z = A := ha.move_eq hz
  rw [he]

theorem extend_periodic (hM : 0 < M) (c : ℝ) (ha : Flat.Periodic N T A) :
    Flat.Periodic (N*M) (T*M) (Slab.extend M c A) := by
  apply Flat.of_anchor_move hM
  intro z hz
  funext e
  change Slab.extend M c A (shift (M • z) e) = _
  rw [Slab.extend,← (shift z).tsum_eq]
  apply tsum_congr
  intro b
  have he := Slab.covariant hM c z e b
  rw [Slab.angles,Slab.angles] at he
  have hh : A (shift z b) = A b := congrFun (ha.move_eq hz) b
  rw [hh,(div_left_inj₀ (by positivity : (M:ℝ) ≠ 0)).mp he]

def total (N T : ℕ) [NeZero N] [NeZero T] (g : Site → ℝ) :=
  ∑ z : Point N T, g (Grid.site z)

variable [NeZero N] [NeZero T] {g : Site → ℝ}

theorem total_translate (h : Recurrent N T g) (v : Site) :
    total N T (fun x => g (x+v)) = total N T g := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (project N T v))
    (fun z => g (Grid.site z)))
  exact sum_congr rfl fun z _ => h (by rw [project_add,project_site,project_site]; rfl)

theorem total_difference (h : Recurrent N T g) (i : Dir) :
    total N T (fun x => g (step x i) - g x) = 0 := by
  rw [total,sum_sub_distrib]
  exact sub_eq_zero.mpr (total_translate h (Pi.single i 1))

theorem total_cells [NeZero M] (h : Recurrent (N*M) (T*M) g) :
    total (N*M) (T*M) g =
      ∑ z : Point N T, ∑ a : Fiber.Alias M, g (site (Grid.site z) a) := by
  rw [total,← Flat.locate_bijective.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [Flat.locate,Flat.spread,h.sample]
  rfl

theorem total_signal [NeZero M] (hc : Short c) (ha : Flat.Periodic N T A) :
    Flat.power N T M c A =
      total (N*M) (T*M) (fun x => power c (signal M c A x)) / (M:ℝ)^3 := by
  have hp : Recurrent (N*M) (T*M) (fun x => power c (signal M c A x)) :=
    fun _ _ h => congrArg _ (signal_periodic hc (NeZero.pos M) ha h)
  rw [total_cells hp,sum_div]
  rfl

end KS.SlabTime
