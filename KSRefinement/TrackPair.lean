import KSRefinement.TrackMotion

/-!
# Bounds for two quaternion motions

Keep the two size bounds and the difference bound together when
estimating words in paths and their conjugates.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

structure Pair (P R : Motion N) (b c d : ℝ) : Prop where
  left : ‖P‖ ≤ b
  right : ‖R‖ ≤ b
  sub : ‖P-R‖ ≤ c*d

namespace Pair
variable {b' c' : ℝ}

theorem pos (h : Pair P R b c d) : 0 ≤ b := (norm_nonneg _).trans h.left

theorem times (h : Pair P R b c d) : 0 ≤ c*d := (norm_nonneg _).trans h.sub

theorem enlarge (h : Pair P R b c d) (hd : 0 ≤ d) (hb : b ≤ b') (hc : c ≤ c') :
    Pair P R b' c' d :=
  ⟨h.left.trans hb,h.right.trans hb,h.sub.trans (mul_le_mul_of_nonneg_right hc hd)⟩

theorem add (h : Pair P R b c d) (k : Pair Q H b' c' d) :
    Pair (P+Q) (R+H) (b+b') (c+c') d := by
  refine ⟨(norm_add_le ..).trans (add_le_add h.left k.left),
    (norm_add_le ..).trans (add_le_add h.right k.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add h.sub k.sub)

theorem minus (h : Pair P R b c d) (k : Pair Q H b' c' d) :
    Pair (P-Q) (R-H) (b+b') (c+c') d := by
  refine ⟨(norm_sub_le ..).trans (add_le_add h.left k.left),
    (norm_sub_le ..).trans (add_le_add h.right k.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le ..).trans (add_le_add h.sub k.sub)

theorem mul (h : Pair P R b c d) (k : Pair Q H b' c' d) :
    Pair (P*Q) (R*H) (b*b') (c*b'+b*c') d := by
  refine ⟨(norm_mul_le ..).trans (mul_le_mul h.left k.left (norm_nonneg _) h.pos),
    (norm_mul_le ..).trans (mul_le_mul h.right k.right (norm_nonneg _) h.pos),?_⟩
  rw [show P*Q-R*H = (P-R)*Q+R*(Q-H) by rw [sub_mul,mul_sub,sub_add_sub_cancel],add_mul,
    mul_right_comm c b' d,mul_assoc b]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans (mul_le_mul h.sub k.left (norm_nonneg _) h.times))
    ((norm_mul_le ..).trans (mul_le_mul h.right k.sub (norm_nonneg _) h.pos)))

theorem adj (h : Pair P R b c d) : Pair (star P) (star R) b c d := by
  exact ⟨(norm_star _).trans_le h.left,(norm_star _).trans_le h.right,
    (congrArg norm (star_sub P R).symm).trans_le ((norm_star _).trans_le h.sub)⟩

theorem scale (h : Pair P R b c d) {a : ℝ} (ha : |a| ≤ r) :
    Pair (a • P) (a • R) (r*b) (r*c) d := by
  constructor
  · refine (norm_smul a P).trans_le ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul ha h.left (norm_nonneg _) ((abs_nonneg a).trans ha)
  · refine (norm_smul a R).trans_le ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul ha h.right (norm_nonneg _) ((abs_nonneg a).trans ha)
  refine (congrArg norm (smul_sub a P R).symm).trans_le ((norm_smul a (P-R)).trans_le ?_)
  rw [Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul ha h.sub (norm_nonneg _) ((abs_nonneg a).trans ha)

theorem reindex (h : Pair P R b c d) (l : Link N → Link N) :
    Pair (fun e => P (l e)) (fun e => R (l e)) b c d :=
  ⟨(pi_norm_le_iff_of_nonneg h.pos).mpr fun e => (norm_le_pi_norm P (l e)).trans h.left,
   (pi_norm_le_iff_of_nonneg h.pos).mpr fun e => (norm_le_pi_norm R (l e)).trans h.right,
   (pi_norm_le_iff_of_nonneg h.times).mpr fun e => (norm_le_pi_norm (P-R) (l e)).trans h.sub⟩

end Pair

end KS.Microscopic.Path
