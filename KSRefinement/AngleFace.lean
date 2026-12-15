import KSRefinement.GaussianComparison

/-!
# A plaquette in absolute logarithms

Only the four participating links need to satisfy the chord bound.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Grid Wilson
open scoped Classical Matrix

variable {N T : ℕ} [NeZero N] [NeZero T] {U : Links} {x : Site} {i j : Fin 3} {d b : ℝ}

def angleCurl (U : Links) (x : Site) (i j l : Fin 3) :=
  angle (U (x,i)) l + angle (U (step x i,j)) l - angle (U (step x j,i)) l - angle (U (x,j)) l

structure FaceBox (U : Links) (x : Site) (i j : Fin 3) (d : ℝ) : Prop where
  first : gap (U (x,i)) ≤ d
  second : gap (U (step x i,j)) ≤ d
  third : gap (U (step x j,i)) ≤ d
  fourth : gap (U (x,j)) ≤ d

theorem FaceBox.of_all (hu : ∀ e, gap (U e) ≤ d) (x : Site) (i j : Fin 3) :
    FaceBox U x i j d := ⟨hu _,hu _,hu _,hu _⟩

theorem FaceBox.word (h : FaceBox U x i j d) (l : Fin 3) :
    LinearWord l (face U x i j) (angleCurl U x i j l) (4*d) := by
  have hu := (((LinearWord.letter l h.first).mul (LinearWord.letter l h.second)).mul
    (LinearWord.letter l h.third).inv).mul (LinearWord.letter l h.fourth).inv
  rw [show 4*d = d+d+d+d by ring]
  simpa only [angleCurl,angle,sub_eq_add_neg,face] using hu

theorem FaceBox.linear (h : FaceBox U x i j d) (hf : gap (face U x i j) ≤ b) (l : Fin 3) :
    |angleCurl U x i j l| ≤ 4*Axial.logCost*(4*d)^2 + coordCost*b := by
  have hh := (h.word l).log_bound
  have hv := (component_le l _).trans (mul_le_mul_of_nonneg_left hf coordCost_nonneg)
  rw [← sub_add_cancel (angleCurl U x i j l) (component l (face U x i j))]
  exact (abs_add_le _ _).trans (add_le_add hh hv)

theorem FaceBox.chord (h : FaceBox U x i j d) (hd : 4*d < Chart.width/4)
    (hb : ∀ l, |angleCurl U x i j l| ≤ b) :
    gap (face U x i j) ≤ 3*(b+4*Axial.logCost*(4*d)^2) := by
  have hu : gap (face U x i j) < Chart.width/4 := (h.word 0).length.trans_lt hd
  have hc : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  have hl := Axial.logCost_pos
  have hh : ‖angle (face U x i j)‖ ≤ b+4*Axial.logCost*(4*d)^2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
    rw [Real.norm_eq_abs,angle]
    rw [← sub_sub_cancel (angleCurl U x i j l) (component l (face U x i j))]
    exact (abs_sub _ _).trans (add_le_add (hb l) (h.word l).log_bound)
  exact (congrArg gap (rotate_angle hu).symm).trans_le
    ((rotate_gap _).trans (mul_le_mul_of_nonneg_left hh (by norm_num)))

theorem chord_regular (hu : ∀ e, gap (U e) ≤ d) : Axial.Regular (4*d) U :=
  fun x i j => ((FaceBox.of_all hu x i j).word 0).length

theorem curl_angles (hu : Repeats N T U) (f : Colored (Plaquette N T)) :
    baseCurl (coarseAngles N T U) f =
      angleCurl U (site f.1.1) f.1.2.1 f.1.2.2 f.2 := by
  have he (a : Site) (b : Fin 3) :
      U (site (project N T a),b) = U (a,b) := hu _ _ (project_site _) _
  simp only [baseCurl,channels,gridCurl,readGrid,curl,liftGrid,channel,coarseAngles,he,angleCurl]

theorem distance_step (N T : ℕ) [NeZero N] [NeZero T] (x : Site) (i : Fin 3) :
    dist (position (project N T (step x i))) (position (project N T x)) ≤ 1 := by
  apply (dist_project N T _ _).trans
  rw [step,add_sub_cancel_left]
  have h : size (Pi.single i 1) ≤ 1 := by
    refine Finset.sup_le fun j _ => ?_
    simp only [Pi.single_apply]
    split <;> simp
  exact_mod_cast h

end KS.Flat
