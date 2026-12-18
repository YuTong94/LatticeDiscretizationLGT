import KSRefinement.MovingHaar
import KSRefinement.PeriodicDomain

/-!
# The group-valued output on the free links

The grouping parameter is the number of binary steps. The fine
periods are the coarse periods times the grouping side. Repeated
links in short periods are evaluated on the periodic lift.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Cover Axial MeasureTheory
open scoped Classical

set_option synthInstance.maxSize 1024

variable {N T k : ℕ}

def coarseField (B : Bond N T → SU2) := lift ((chart N T).pack B)

def freeField (k : ℕ) (u : Fine N T k → SU2) := lift (insertFree u)

def freeReference (k : ℕ) (B : Bond N T → SU2) (i : Fine N T k) :=
  reference (2^k) (coarseField B) (site i.val.1,i.val.2)

def blockOutput (k : ℕ) (u : Fine N T k → SU2) (i : Bond N T) :=
  Binary.raw^[k] (freeField k u) (site i.1,i.2)

theorem reference_cont (k N T : ℕ) : Continuous (freeReference (N := N) (T := T) k) :=
  continuous_pi fun _ => (continuous_apply _).comp ((reference_continuous _).comp
    (continuous_lift.comp (chart N T).cont_back))

theorem freeField_cont (k N T : ℕ) : Continuous (freeField (N := N) (T := T) k) :=
  continuous_lift.comp (cont_insertFree ..)

variable [NeZero N] [NeZero T]

theorem block_measurable (k N T : ℕ) [NeZero N] [NeZero T] :
    Measurable (blockOutput (N := N) (T := T) k) :=
  measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp
    ((Binary.measurable_raw.iterate k).comp (freeField_cont k N T).measurable)

theorem coarse_read (B : Bond N T → SU2) (i : Bond N T) :
    coarseField B (site i.1,i.2) = B i := by
  rw [coarseField,← chart_site _ i,(chart N T).read_pack]

theorem free_read (u : Fine N T k → SU2) (i : Fine N T k) :
    freeField k u (site i.val.1,i.val.2) = u i := by
  rw [freeField,← chart_site _ i.val,insertFree,(chart _ _).read_pack,dite_eq_right i.2]

theorem block_field (k : ℕ) (u : Fine N T k → SU2) :
    coarseField (blockOutput k u) = Binary.raw^[k] (freeField k u) := by
  have hp : Repeats N T (Binary.raw^[k] (freeField k u)) :=
    Repeats.iterate Binary.translate_raw (repeats _)
  funext ⟨x,i⟩
  have hh : Repeats N T (coarseField (blockOutput k u)) := repeats _
  rw [hh _ _ (project_site _).symm,hp _ _ (project_site _).symm]
  exact coarse_read (blockOutput k u) (project N T x,i)

theorem planted_field (k : ℕ) (B : Bond N T → SU2) (x : Source N T k → ℝ) :
    freeField k (linksAt (freeReference k B) x) = background N T k (coarseField B) x := by
  let s : ℕ := 2^k
  have hs : 0 < s := by unfold s; positivity
  have hp : Repeats (N*s) (T*s) (background N T k (coarseField B) x) :=
    realize_period hs (repeats _) (inflate_period _)
  have ha : Fixed s (background N T k (coarseField B) x) :=
    realize_fixed hs (dvd_mul_left ..) (dvd_mul_left ..) _ _
  let u := linksAt (freeReference k B) x
  have hu : Repeats (N*s) (T*s) (freeField k u) := repeats _
  have hf : Fixed s (freeField k u) := free_fixed hs (dvd_mul_left ..) (dvd_mul_left ..) u
  suffices h : ∀ e : Bond (N*s) (T*s),
      freeField k u (site e.1,e.2) = background N T k (coarseField B) x (site e.1,e.2) by
    funext ⟨z,i⟩
    exact (hu _ _ (project_site _).symm i).trans
      ((h (project (N*s) (T*s) z,i)).trans (hp _ _ (project_site _) i))
  intro e
  by_cases he : isTree s e
  · exact (hf _ he).trans (ha _ he).symm
  rw [free_read u ⟨e,he⟩]
  change rotate (colors x ⟨e,he⟩) * _ = _
  rw [background,realize]
  have heq : array x (site e.1,e.2) = colors x ⟨e,he⟩ :=
    congrFun (squeeze_inflate (N := N*s) (T := T*s) (s := s) (colors x)) ⟨e,he⟩
  rw [heq]
  rfl

theorem block_log (k : ℕ) (B : Bond N T → SU2) (x : Source N T k → ℝ) :
    hard N T k (coarseField B) x =
      linkLog B (blockOutput k (linksAt (freeReference k B) x)) := by
  funext e
  rw [hard,constraint,linkLog,blockOutput,planted_field,coarse_read _ e.1]
  rfl

theorem block_write {δ d : ℝ} (B : Bond N T → SU2) (hb : Axial.Regular δ (coarseField B))
    (hd : 0 ≤ δ) (hx : 0 < d) (hc : 16^k * (3*d+8*δ) < Chart.width/4)
    (x : Source N T k → ℝ) (hn : ‖x‖ < d) :
    linksAt B (hard N T k (coarseField B) x) =
      blockOutput k (linksAt (freeReference k B) x) := by
  funext i
  rw [linksAt,blockOutput,planted_field]
  have hu : colors (hard N T k (coarseField B) x) i =
      angle (Binary.raw^[k] (background N T k (coarseField B) x) (site i.1,i.2) *
        (B i)⁻¹) := by
    funext j
    rw [colors,hard,constraint,coarse_read _ i]
    rfl
  have he := constraint_small (B := coarseField B) (Z := array x) k (site i.1,i.2)
    (fun _ _ => hb _) hd hx.le (fun a => (array_bound x a).trans hn.le)
  rw [coarse_read _ i] at he
  rw [hu,background,rotate_angle (he.trans_lt hc),inv_mul_cancel_right]

theorem free_deviation {δ : ℝ} (u : Fine N T k → SU2)
    (hr : Axial.Regular δ (freeField k u)) (hd : 0 ≤ δ) (i : Fine N T k) :
    gap (u i * (freeReference k (blockOutput k u) i)⁻¹) ≤ deviationCost k * δ := by
  have hf : Fixed (2^k) (freeField k u) :=
    free_fixed (by positivity) (dvd_mul_left ..) (dvd_mul_left ..) u
  have he := deviation_bound (U := freeField k u) k (site i.val.1,i.val.2) hd
    (fun _ _ => hr _)
  rw [deviation,Cube.displacement,fixed_eq (by positivity) hf,free_read u i] at he
  rw [freeReference,block_field]
  exact he

end KS.Flat
