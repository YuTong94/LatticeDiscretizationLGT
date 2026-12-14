import KSRefinement.InducedComposition

/-!
# Exact gauge covariance and translation for induced lifts

The longitudinal average of a gradient telescopes. The same path
identity is used below to estimate physical derivatives.
-/

noncomputable section
namespace KS.Block
open Fiber Real Finset
open Cover (Site Edge step anchor)

variable {M N : ℕ} {c : ℝ}

def walk (x : Site) (i : Dir) (j : ℕ) : Site := x + Pi.single i (j:ℤ)

@[simp] theorem walk_zero (x : Site) (i : Dir) : walk x i 0 = x := by simp [walk]

theorem walk_succ (x : Site) (i : Dir) (j : ℕ) :
    walk x i (j+1) = step (walk x i j) i := by
  simp [walk,step,Pi.single_add,add_assoc]

theorem walk_multiple (M : ℕ) (x y : Site) (i : Dir) :
    walk (M • x + y) i M = M • step x i + y := by
  have he : M • (Pi.single i (1:ℤ) : Site) = Pi.single i (M:ℤ) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [Pi.smul_apply]
    simp [hj,Pi.smul_apply]
  rw [walk,step,smul_add,he,add_right_comm]

theorem walk_sum (M : ℕ) (g : Site → ℝ) (x : Site) (i : Dir) :
    ∑ j : Fin M, (g (step (walk x i j.val) i) - g (walk x i j.val)) =
      g (walk x i M) - g x := by
  simp only [← walk_succ]
  rw [Fin.sum_univ_eq_sum_range (fun k => g (walk x i (k+1)) - g (walk x i k)),
    sum_range_sub (fun k => g (walk x i k)),walk_zero]

def averaged (M : ℕ) (g : Site → ℝ) (x : Site) :=
  (∑ u : Alias M, ∑ w : Alias M, g (M • x + (anchor u + -anchor w))) / (M:ℝ)^7

theorem block_grad (M : ℕ) (g : Site → ℝ) (a : Edge) :
    block M (Cover.grad g) a = Cover.grad (averaged M g) a := by
  rcases a with ⟨x,i⟩
  have he (u w : Alias M) (j : Fin M) :
      sample (x,i) (u,w,j) = (walk (M • x + (anchor u + -anchor w)) i j.val,i) := by
    simp [walk,sample,offset,add_assoc]
  rw [block,mean,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,he,Cover.grad,walk_sum,walk_multiple,averaged]
  simp only [sum_sub_distrib,sub_div]

theorem gauge (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) : Cover.GaugeRows (angles M N c) := by
  intro x
  obtain ⟨g,hg⟩ := (Slab.wave_gauge hc (mul_pos hM hN)).gauge
    (Slab.physical_row hc (mul_pos hM hN)) x
  refine ⟨fun z => averaged M g z / N,fun a => ?_⟩
  have hh := block_hasSum M a
    (f := fun e b => Slab.physical (M*N) c e b * Cover.grad (Cover.spike x) b)
    (g := Cover.grad g) hg
  rw [block_grad] at hh
  simpa only [angles,induced,block_mul,Cover.grad,div_mul_eq_mul_div,← sub_div] using
    hh.div_const (N:ℝ)

theorem sample_shift (M : ℕ) (a : Edge) (i : Dir) (s : Sample M) :
    sample (step a.1 i,a.2) s = (walk (sample a s).1 i M,a.2) := by
  simp only [sample,walk_multiple]

theorem covariant (hM : 0 < M) (hN : 0 < N) (c : ℝ) : Cover.Covariant N (angles M N c) := by
  intro y a b
  have he : Cover.Covariant (M*N) (Slab.physical (M*N) c) := by
    intro z i j
    have hh := Slab.covariant (mul_pos hM hN) c z i j
    unfold Slab.angles at hh
    exact (div_left_inj' (Nat.cast_ne_zero.mpr (mul_pos hM hN).ne')).mp hh
  simp only [angles,induced,block,sample_translate,← mul_smul,he y]

end KS.Block
