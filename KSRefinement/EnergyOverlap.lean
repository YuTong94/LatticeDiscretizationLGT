import KSRefinement.GridEnergy

/-!
# Bounded overlap and the deterministic estimate (R1)

For each fixed offset the embedded coarse lattice maps injectively
into the fine torus. This avoids any large-volume condition, including
when several offsets coincide after projection.
-/

noncomputable section
namespace KS.Grid
open Cover Axial Binary Finset
open scoped Classical

variable {N T s : ℕ}

theorem project_cancel {v : Site} (hs : 0 < s)
    (h : project (N*s) (T*s) (s • v) = 0) : project N T v = 0 := by
  have aux {n : ℕ} {x : ℤ} (hx : ((s • x:ℤ) : ZMod (n*s)) = 0) : (x : ZMod n) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,nsmul_eq_mul,Nat.cast_mul,mul_comm (n:ℤ)] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.dvd_of_mul_dvd_mul_left (by positivity) hx)
  exact Prod.ext (aux (congrArg Prod.fst h)) (Prod.ext
    (aux (congrArg (fun p => p.2.1) h)) (aux (congrArg (fun p => p.2.2) h)))

def embed (N T s : ℕ) (v : Site) (z : Point N T) : Point (N*s) (T*s) :=
  project _ _ (s • site z + v)

variable [NeZero N] [NeZero T]

theorem embed_injective (hs : 0 < s) (v : Site) : Function.Injective (embed N T s v) := by
  intro x y he
  rw [embed,embed,project_add,project_add,add_left_inj] at he
  have hh := project_cancel (v := site x-site y) (N := N) (T := T) hs
    (by rw [smul_sub,project_sub,he,sub_self])
  rwa [project_sub,project_site,project_site,sub_eq_zero] at hh

def totalCost (N T : ℕ) [NeZero N] [NeZero T] (U : Links) :=
  ∑ x : Point N T, siteCost U (site x)

theorem total_nonneg (N T : ℕ) [NeZero N] [NeZero T] (U : Links) : 0 ≤ totalCost N T U :=
  sum_nonneg fun _ _ => siteCost_nonneg _ _

theorem shifted [NeZero s] {U : Links} (hu : Repeats (N*s) (T*s) U) (v : Site) :
    (∑ x : Point N T, siteCost U (s • site x + v)) ≤ totalCost (N*s) (T*s) U := by
  let f : Point (N*s) (T*s) → ℝ := fun y => siteCost U (site y)
  have hh (x : Point N T) : siteCost U (s • site x + v) = f (embed _ _ _ v x) :=
    hu.cost (project_site _).symm
  simp_rw [hh]
  rw [← sum_image (embed_injective (N := N) (T := T) (NeZero.pos s) v).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => siteCost_nonneg _ _

theorem overlap [NeZero s] {U : Links} (hu : Repeats (N*s) (T*s) U) (r : ℕ) :
    (∑ x : Point N T, localCost r U (s • site x)) ≤
      (Fintype.card (Box r):ℝ) * totalCost (N*s) (T*s) U := by
  unfold localCost
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun u _ => shifted hu (displacement (r := r) u))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

def loss : ℝ := (3*640^2) * Fintype.card (Box 5)

theorem loss_ge : 1 ≤ loss := by
  have h : (1:ℝ) ≤ Fintype.card (Box 5) := by exact_mod_cast Fintype.card_pos
  unfold loss
  linarith only [h]

theorem Repeats.one_step {U : Links} (h : Repeats (N*2) (T*2) U) :
    totalCost N T (raw U) ≤ loss * totalCost (N*2) (T*2) U := by
  refine (sum_le_sum (s := univ) (fun x _ => one_site U (site (N := N) (T := T) x))).trans ?_
  rw [← mul_sum,loss,mul_assoc (3*640^2:ℝ)]
  exact mul_le_mul_of_nonneg_left (overlap h 5) (by norm_num : 0 ≤ (3*640^2:ℝ))

theorem Repeats.many_steps {k : ℕ} {U : Links} (h : Repeats (N*2^k) (T*2^k) U) :
    totalCost N T (raw^[k] U) ≤ loss^k * totalCost (N*2^k) (T*2^k) U := by
  induction k generalizing N T with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ',← mul_assoc] at h ⊢
    rw [Function.iterate_succ_apply',mul_assoc loss]
    exact (h.iterate translate_raw).one_step.trans
      (mul_le_mul_of_nonneg_left (ih h) (zero_le_one.trans loss_ge))

theorem R1 {n i : ℕ} (hi : i ≤ n) (U : Trial.States N T n) :
    W (endpoint N T n i U) ≤ loss^(n-i) * W U := by
  have hu : Repeats (N*2^i*2^(n-i)) (T*2^i*2^(n-i)) (lift U) := by
    rw [mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le hi]
    exact repeats U
  have he := hu.many_steps
  simp only [mul_assoc,← pow_add,Nat.add_sub_of_le hi] at he
  rw [W,lift_endpoint hi]
  exact he

theorem grouped_R1 {n i k : ℕ} (hi : i ≤ n) (hk : n-i ≤ k) (U : Trial.States N T n) :
    W (endpoint N T n i U) ≤ loss^k * W U :=
  (R1 hi U).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ loss_ge hk) (W_nonneg _))

end KS.Grid
