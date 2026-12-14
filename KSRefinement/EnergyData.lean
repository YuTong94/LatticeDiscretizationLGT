import KSRefinement.EnergyWeight

/-!
# Initial spatial curl and pulled-back endpoint displacements

At microscopic mesh 1/N all three curls are in output length units.
The first two components are the total displacement of the outgoing
spatial links during a single rescaled slab.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge size cell step)
open Fiber (Dir)
open Real

variable {c : ℝ} {N : ℕ} {x y : Site}

def face (N : ℕ) (c : ℝ) (b : Edge) (x : Site) (i j : Dir) :=
  Slab.increment N c (x,j) i b - Slab.increment N c (x,i) j b

def base (N : ℕ) (c : ℝ) (b : Edge) : Flux := fun x => constant (face N c b x 1 2)
def endpoint (N : ℕ) (c : ℝ) (b : Edge) : Velocity := fun x =>
  (constant (face N c b x 0 1),constant (face N c b x 0 2))

def localCost (c : ℝ) := 4 * Slab.holderCost c
def dataCost (c : ℝ) := 2 * Slab.gradientCost c

theorem localCost_pos (hc : 0 < c) : 0 < localCost c :=
  mul_pos (by norm_num) (Slab.holderCost_pos hc)

theorem dataCost_pos (hc : 0 < c) : 0 < dataCost c :=
  mul_pos zero_lt_two (Slab.gradientCost_pos hc)

theorem face_bound (hc : 0 < c) (hN : 0 < N) (b : Edge) (x : Site) (i j : Dir) :
    |face N c b x i j| ≤ dataCost c * weight N c b x := by
  refine (abs_sub _ _).trans ((add_le_add (Slab.gradient_bound hc hN x j i b)
    (Slab.gradient_bound hc hN x i j b)).trans ?_)
  rw [dataCost,← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_dom _ _ _ _)
    (mul_nonneg zero_le_two (Slab.gradientCost_pos hc).le)

theorem base_bound (hc : 0 < c) (hN : 0 < N) (b : Edge) :
    Bound (weight N c b) (dataCost c) (base N c b) := by
  intro x
  rw [base,constant_norm]
  exact face_bound hc hN _ _ _ _

theorem endpoint_bound (hc : 0 < c) (hN : 0 < N) (b : Edge) :
    Bound (weight N c b) (dataCost c) (endpoint N c b) := by
  intro x
  rw [endpoint,Prod.norm_def,constant_norm,constant_norm]
  exact max_le (face_bound hc hN _ _ _ _) (face_bound hc hN _ _ _ _)

theorem face_shift (hc : 0 < c) (hN : 0 < N) (b : Edge) (x : Site)
    (hy : size y ≤ 1) (i j : Dir) :
    |face N c b (x+y) i j - face N c b x i j| ≤
      2 * Slab.holderCost c / √(N:ℝ) * weight N c b x := by
  rw [face,face,sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add (difference_bound hc hN b x hy j i)
    (difference_bound hc hN b x hy i j))).trans_eq (by ring)

theorem constant_sub (a b : ℝ) : constant a - constant b = constant (a-b) := rfl

theorem local_data (hc : 0 < c) (hN : 0 < N) (b : Edge) :
    LocalData (weight N c b) (localCost c / √(N:ℝ)) (base N c b) (endpoint N c b) := by
  let K := 2 * Slab.holderCost c / √(N:ℝ)
  have hk : localCost c / √(N:ℝ) = K + K := by rw [localCost]; unfold K; ring
  have := Slab.holderCost_pos hc
  have hp : 0 ≤ K := by unfold K; positivity
  rw [hk]
  refine ⟨weight_control hc hN b,add_nonneg hp hp,?_,?_⟩
  · intro x
    have hu (i : Dir) : |face N c b (back x i) 1 2 - face N c b x 1 2| ≤ K * weight N c b x := by
      rw [back,sub_eq_add_neg]
      exact face_shift (y := -Pi.single i 1) hc hN b x (by rw [Cover.size_neg]; exact size_unit i) 1 2
    simp only [adjoint,base,Prod.norm_def,constant_sub,constant_norm]
    rw [abs_sub_comm (face N c b x 1 2)]
    exact (max_le (hu 2) (hu 1)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hp) (weight_pos _ _ _ _).le)
  intro x
  simp only [curl,endpoint,constant_sub,constant_norm]
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (face_shift hc hN b x (size_unit 1) 0 2)
    (face_shift hc hN b x (size_unit 2) 0 1))

def electric (N : ℕ) (c : ℝ) (b : Edge) := speed c (base N c b) (endpoint N c b)
def spatial (N : ℕ) (c : ℝ) (b : Edge) := magnetic c (base N c b) (endpoint N c b)
def curveCost (c : ℝ) := 17 * localCost c + dataCost c

theorem curveCost_pos (hc : 0 < c) : 0 < curveCost c :=
  add_pos (mul_pos (by norm_num) (localCost_pos hc)) (dataCost_pos hc)

theorem local_le (hc : 0 < c) (hN : 0 < N) :
    localCost c / √(N:ℝ) ≤ localCost c :=
  div_le_self (localCost_pos hc).le (Real.one_le_sqrt.mpr (by exact_mod_cast hN))

theorem electric_bound (hc : Short c) (hN : 0 < N) (b : Edge) :
    Bound (weight N c b) (curveCost c) (electric N c b) := by
  refine ((local_data hc.1 hN b).velocity_bound hc (endpoint_bound hc.1 hN b)).mono
    (weight_control hc.1 hN b) ?_
  rw [curveCost]
  linarith only [local_le hc.1 hN,localCost_pos hc.1]

theorem spatial_bound (hc : Short c) (hN : 0 < N) (b : Edge) :
    Bound (weight N c b) (curveCost c) (spatial N c b) := by
  exact ((local_data hc.1 hN b).magnetic_bound hc (base_bound hc.1 hN b)).mono
    (weight_control hc.1 hN b) (add_le_add (mul_le_mul_of_nonneg_left (local_le hc.1 hN)
    (by norm_num)) le_rfl)

end KS.SlabTime
