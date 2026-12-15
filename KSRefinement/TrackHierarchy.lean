import KSRefinement.TrackDiagonal

/-!
# Normalized transport hierarchy at all finite orders

Each coefficient is a sum over links. The local source for the next
order uses left derivatives of these sums. Normalization removes the
explicit time powers from this recurrence.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}
open Hamiltonian
variable {i : Link N × Fin 3}

def total (r : Link N → Data N → ℝ) (p : Data N) := ∑ e, r e p

theorem total_good {r : Link N → Data N → ℝ} (hr : ∀ e, Good (r e)) : Good (total r) :=
  Good.sum fun e _ => hr e

theorem ray_total {r : Link N → Data N → ℝ} (hr : ∀ e, Good (r e)) (hp : Safe p) :
    rayDerivative (total r) p = ∑ e, rayDerivative (r e) p := by
  unfold rayDerivative total
  rw [fderiv_sum (fun e _ => (hr e).diff hp),
    ContinuousLinearMap.sum_apply]

def seed (e : Link N) (p : Data N) := -(1/2:ℝ) * divergence e p

theorem seed_good (e : Link N) : Good (seed e) := (divergence_good e).scale _

def layerLap (H : Data N → ℝ) (e : Link N) (p : Data N) :=
  ∑ j : Fin 3, leftD (e,j) (leftD (e,j) H) p

def layerPair (H K : Data N → ℝ) (e : Link N) (p : Data N) :=
  ∑ j : Fin 3, leftD (e,j) H p * leftD (e,j) K p

def source (n : ℕ) (u : ℕ → Data N → ℝ) (e : Link N) (p : Data N) :=
  (1/2:ℝ) * (layerLap (u n) e p +
    ∑ k ∈ range (n+1), layerPair (u k) (u (n-k)) e p)

theorem source_good {u : ℕ → Data N → ℝ} (hu : ∀ k ≤ n, Good (u k)) (e : Link N) :
    Good (source n u e) := by
  unfold source
  apply Good.scale
  apply Good.add
  · exact Good.sum fun j _ => ((hu n le_rfl).left (e,j)).left _
  refine Good.sum fun k hk => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  exact Good.sum fun j _ => ((hu k h).left (e,j)).mul ((hu (n-k) (Nat.sub_le ..)).left _)

def layers (N : ℕ) [NeZero N] : ℕ → Link N → Data N → ℝ
  | 0 => fun e => firstTerm (seed e)
  | n+1 => fun e => nextTerm n (source n
      (fun k => if _ : k ≤ n then total (layers N k) else fun _ => 0) e)
termination_by n => n

def normalized (n : ℕ) : Data N → ℝ := total (layers N n)

theorem layer_zero (e : Link N) : layers N 0 e = firstTerm (seed e) := by rw [layers]

omit [NeZero N] in
theorem source_ext {u v : ℕ → Data N → ℝ} (h : ∀ k ≤ n, u k = v k) (e : Link N) :
    source n u e = source n v e := by
  ext p
  rw [source,source,h _ le_rfl]
  apply congrArg (fun r => (1/2:ℝ) * (layerLap (v n) e p + r))
  refine sum_congr rfl fun k hk => ?_
  rw [h _ (Nat.le_of_lt_succ (mem_range.mp hk)),h _ (Nat.sub_le ..)]

theorem layer_succ (n : ℕ) (e : Link N) :
    layers N (n+1) e = nextTerm n (source n normalized e) := by
  rw [layers]
  apply congrArg (nextTerm n)
  apply source_ext
  intro k hk
  simp [hk,normalized]

theorem layers_good (n : ℕ) (e : Link N) : Good (layers N n e) := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    cases n with
    | zero => rw [layer_zero]; exact (seed_good e).first
    | succ n =>
      rw [layer_succ]
      exact (source_good (n := n) (u := normalized)
        (fun k hk => total_good (ih k (Nat.lt_succ_of_le hk))) e).next _

theorem normalized_good (n : ℕ) : Good (normalized (N := N) n) := total_good (layers_good _)

theorem normalized_origin (U : Config N) : normalized 0 (inputs U U 0) = 0 := by
  have hd : diagonal (inputs U U 0) = inputs U U 0 := rfl
  have he (e : Link N) : layers N 0 e (inputs U U 0) = 0 := by
    have hh := (seed_good e).first_zero (safe_diagonal U)
    rw [hd] at hh
    exact (congrFun (layer_zero e) (inputs U U 0)).trans hh
  exact Finset.sum_eq_zero (s := univ) (f := fun e => layers N 0 e (inputs U U 0))
    fun e _ => he e

theorem initial_ray (hp : Safe (inputs U W s)) :
    rayDerivative (normalized 0) (inputs U W s) =
      (3 * (Micro.edges N:ℝ) - ∑ e : Link N, divergence e (inputs U W s))/2 := by
  rw [normalized,ray_total (layers_good 0) hp]
  have hd : diagonal (inputs U W s) = inputs U U 0 := rfl
  simp only [layer_zero,fun e => (seed_good e).first_transport hp,hd,seed,divergence_diag,
    sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Micro.edges]
  ring

theorem higher_ray (hp : Safe p) (n : ℕ) :
    ((n:ℝ)+1) * normalized (n+1) p + rayDerivative (normalized (n+1)) p =
      ∑ e, source n normalized e p := by
  unfold normalized
  rw [ray_total (layers_good (n+1)) hp,total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [layer_succ]
  exact (source_good (n := n) (u := normalized) (fun k _ => normalized_good _) e).next_transport hp n

end KS.Microscopic.Path
