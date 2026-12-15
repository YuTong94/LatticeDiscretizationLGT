import KSRefinement.KernelCost

/-!
# Matrix jets with exponential decay in the two entry labels
-/
noncomputable section
namespace KS.Decay
open Finset Smooth Real Filter Topology
open scoped Matrix

variable {I J K Z E F : Type} [PseudoMetricSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : I → Z} {q : J → Z} {r : K → Z} {V : VolumeProfile}
  {x : E} {n m : ℕ} {a b : KernelCost} {M N : E → Matrix I J ℝ}

def MatrixJet (n : ℕ) (p : I → Z) (q : J → Z) (a : KernelCost)
    (M : E → Matrix I J ℝ) (x : E) :=
  ∀ i j, AtBound n (fun y => M y i j) x (a.weight (p i) (q j))

def matDir (M : E → Matrix I J ℝ) (u : E) (x : E) : Matrix I J ℝ :=
  Matrix.of fun i j => fixedDir (fun y => M y i j) u x

namespace MatrixJet

theorem lower (h : MatrixJet n p q a M x) (hm : m ≤ n) : MatrixJet m p q a M x :=
  fun i j => (h i j).lower hm

theorem mono (h : MatrixJet n p q a M x) (hr : b.rate ≤ a.rate) (hs : a.size ≤ b.size) :
    MatrixJet n p q b M x :=
  fun i j => (h i j).mono (KernelCost.weight_mono hr hs _ _)

theorem congr (h : MatrixJet n p q a M x) (he : N =ᶠ[𝓝 x] M) : MatrixJet n p q a N x :=
  fun i j => (h i j).congr (he.mono fun _ hy => congrArg (fun L : Matrix I J ℝ => L i j) hy)

theorem const [Fintype J] {U : Matrix I J ℝ} (hu : ExpRows p q a.rate a.size U) :
    MatrixJet n p q a (fun _ : E => U) x := by
  intro i j
  refine AtBound.const ?_
  rw [Real.norm_eq_abs,KernelCost.weight,dist_comm]
  exact hu.decay _ _

theorem transpose (h : MatrixJet n p q a M x) :
    MatrixJet n q p a (fun y => (M y)ᵀ) x := by
  intro j i
  rw [KernelCost.weight,dist_comm]
  exact h i j

theorem add (h : MatrixJet n p q a M x) (h' : MatrixJet n p q b N x) :
    MatrixJet n p q (a.add b) (fun y => M y + N y) x :=
  fun i j => ((h i j).add (h' i j)).mono (a.weight_add b _ _)

theorem neg (h : MatrixJet n p q a M x) :
    MatrixJet n p q a (fun y => -M y) x := fun i j => (h i j).neg

theorem sub (h : MatrixJet n p q a M x) (h' : MatrixJet n p q b N x) :
    MatrixJet n p q (a.add b) (fun y => M y - N y) x :=
  fun i j => ((h i j).sub (h' i j)).mono (a.weight_add b _ _)

theorem scale (h : MatrixJet n p q a M x) (c : ℝ) :
    MatrixJet n p q (a.scale c) (fun y => c • M y) x := by
  intro i j
  rw [KernelCost.weight,KernelCost.scale]
  simp only [mul_assoc]
  exact (h i j).smul c

theorem mul [Fintype J] {H : E → Matrix J K ℝ} (h : MatrixJet n p q a M x)
    (h' : MatrixJet n q r b H x) (hq : V.Controls q) :
    MatrixJet n p r (a.product b V n) (fun y => M y * H y) x := by
  intro i l
  simp only [Matrix.mul_apply]
  exact (AtBound.sum (s := univ) fun j _ => (h i j).mul (h' j l)).mono
    (KernelCost.convolution hq a b n _ _)

theorem mulVec [Fintype I] [Fintype J] {v : E → J → ℝ} {C : ℝ}
    (h : MatrixJet n p q a M x) (hv : AtBound n v x C) (hq : V.Controls q) :
    AtBound n (fun y => M y *ᵥ v y) x (2^n * a.mass V * C) := by
  have ha := a.mass_nonneg V
  have hc := hv.nonneg
  refine AtBound.pi (by positivity) fun i => ?_
  simp only [Matrix.mulVec,dotProduct]
  refine (AtBound.sum (s := univ) fun j _ => (h i j).mul (hv.proj j)).mono ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.mass_le hq _) (by positivity)) hc

theorem dir (h : MatrixJet (n+1) p q a M x) {u : E} (hu : ‖u‖ ≤ 1) :
    MatrixJet n p q a (matDir M u) x := fun i j => (h i j).fixedDir_le hu

theorem succ (hs : ∀ i j, ContDiffAt ℝ (↑(n+1 : ℕ)) (fun y => M y i j) x)
    (h0 : ∀ i j, ‖M x i j‖ ≤ a.weight (p i) (q j))
    (hd : ∀ u, ‖u‖ ≤ 1 → MatrixJet n p q b (matDir M u) x) :
    MatrixJet (n+1) p q (a.add b) M x := by
  intro i j
  refine (AtBound.succ (hs i j) (h0 i j) (b.weight_nonneg (p i) (q j))
    fun u hu => hd u hu i j).mono ?_
  exact le_trans (max_le (le_add_of_nonneg_right (b.weight_nonneg _ _))
    (le_add_of_nonneg_left (a.weight_nonneg _ _))) (a.weight_add b _ _)

end MatrixJet

def KernelCost.comp (a : KernelCost) (n : ℕ) (C : ℝ) : KernelCost :=
  ⟨a.rate,AtBound.compCost n a.size C,a.pos,by
    have := a.nonneg
    unfold AtBound.compCost
    positivity⟩

theorem MatrixJet.comp {H : F → Matrix I J ℝ} {f : E → F} {C : ℝ}
    (h : MatrixJet n p q a H (f x)) (hf : AtBound n f x C) :
    MatrixJet n p q (a.comp n C) (H ∘ f) x := by
  intro i j
  refine ((h i j).comp hf).mono ?_
  simp only [KernelCost.weight,KernelCost.comp,AtBound.compCost]
  exact le_of_eq (by ring)

end KS.Decay
