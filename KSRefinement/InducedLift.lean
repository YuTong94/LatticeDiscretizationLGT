import KSRefinement.BlockSymbol

/-!
# Lifts for the induced quadratic energies

The microscopic mesh is finer than the output mesh by M. The input
mesh is coarser than the output mesh by N. The kernel is obtained by
taking one spatial block of the direct microscopic solution.
-/

noncomputable section
namespace KS.Block
open Fiber Strip Real Finset
open Cover (Site Edge)

variable {M N : ℕ} {c : ℝ}

def induced (M N : ℕ) (c : ℝ) (a b : Edge) :=
  block M (fun e => Slab.physical (M*N) c e b) a

def angles (M N : ℕ) (c : ℝ) (a b : Edge) := induced M N c a b / N

def symbol (M N : ℕ) (c : ℝ) (a : Edge) (v : Vector) (z : Point) :=
  block M (fun e => reconstruct (M*N) c e.1 e.2 v z) a

theorem symbol_continuous (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a : Edge) (v : Vector) :
    Continuous (fun θ => symbol M N c a v (center θ)) := by
  unfold symbol block mean
  apply Continuous.div_const
  exact continuous_finset_sum _ fun s _ =>
    (reconstruct_regular hc (mul_pos hM hN) (sample a s).1 (sample a s).2 v).continuous

theorem symbol_group (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    {θ : Momentum} (hθ : ∀ i, |θ i| ≤ π) (a : Edge) (v : Vector) :
    symbol M N c a v (center θ) = ∑ m : Alias N, Cover.probe (Grouping.middle θ m)
      (Grouping.field θ (Slab.lift hc (mul_pos hM hN) hθ v) m) a := by
  unfold symbol
  simp only [Grouping.reconstruct hc hM hN hθ]
  rw [block_sum M a univ (fun m e => reconstruct M c e.1 e.2
    (Grouping.field θ (Slab.lift hc (mul_pos hM hN) hθ v) m) (center (Grouping.middle θ m)))]
  exact sum_congr rfl fun _ _ => block_reconstruct hM hc _ _ _

theorem symbol_periodic (hM : 0 < M) (hN : 0 < N) (c : ℝ) (a : Edge)
    (v : Vector) (z : Point) (k : Site) :
    symbol M N c a v (z + period k) = symbol M N c a v z := by
  simp only [symbol,reconstruct_periodic (mul_pos hM hN)]

theorem real_bound (hc : 0 < c) (hN : 0 < N) (x : Site) (i j : Dir) (θ : Momentum) :
    ‖reconstruct N c x i (axis j) (center θ)‖ ≤ Slab.kernelCost c := by
  have he := translate hN c (Cover.offset N x) (Cover.cell N x) i (axis j) (center θ)
  rw [Cover.decompose] at he
  rw [he,norm_mul,character_norm,one_mul]
  apply (reconstruct_regular hc hN _ _ _).bound _ (tube_center (width_pos hc) θ)
  intro η hη z hz
  simpa only [Slab.kernelCost,axis_norm,mul_one] using
    reconstruct_bound hc hN hη hz (Cover.offset_bound hN x) i (axis j)

theorem symbol_bound (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a : Edge)
    (j : Dir) (θ : Momentum) : ‖symbol M N c a (axis j) (center θ)‖ ≤ Slab.kernelCost c :=
  block_norm hM fun _ => real_bound hc (mul_pos hM hN) _ _ _ _

theorem induced_row (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a : Edge) :
    Summable (induced M N c a) :=
  (block_hasSum M a (f := Slab.physical (M*N) c)
    (fun e => (Slab.physical_row hc (mul_pos hM hN) e).hasSum)).summable

theorem action (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a : Edge) (θ : Momentum)
    (v : Vector) : HasSum (fun b => (induced M N c a b:ℂ) * Cover.probe θ v b)
      (symbol M N c a v (center θ)) := by
  have hh := block_hasSum M a (f := fun e b =>
      (Slab.physical (M*N) c e b:ℂ) * Cover.probe θ v b)
    (g := fun e => reconstruct (M*N) c e.1 e.2 v (center θ))
    (fun e => Slab.plane_action hc (mul_pos hM hN) e θ v)
  exact hh.congr_fun fun b => by rw [induced,block_real,block_mul]

theorem transform (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a : Edge) (j : Dir) :
    Brillouin.Transforms (fun y => (induced M N c a (y,j):ℂ))
      (fun θ => symbol M N c a (axis j) (center θ)) := by
  intro θ
  have hh := block_hasSum M a
    (f := fun e y => (Slab.physical (M*N) c e (y,j):ℂ) * character (center θ) y)
    (g := fun e => reconstruct (M*N) c e.1 e.2 (axis j) (center θ))
    (fun e => Slab.transform hc (mul_pos hM hN) e j θ)
  refine hh.congr_fun fun y => ?_
  simp only [induced,block_real,block_mul]

theorem coefficient (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a b : Edge) :
    Brillouin.coeff (symbol M N c a (axis b.2)) (-b.1) = (induced M N c a b:ℂ) := by
  have hw := (induced_row hc hM hN a).comp_injective (i := fun y => (y,b.2))
    (fun _ _ h => congrArg Prod.fst h)
  have hh := Brillouin.extract (Complex.hasSum_ofReal.mpr hw.hasSum).summable
    (transform hc hM hN a b.2) (-b.1)
  rw [neg_neg] at hh
  exact hh

end KS.Block
