import KSRefinement.TrackColor

/-!
# Gauge-invariant differential operators

Differentiate identities on the open ambient set. The second
derivative acts on the generator field as well as the function.
The partial trace cancels the two orthogonal matrices at one link.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {p : Data N} {e : Link N} {j : Fin 3} {n : ℕ}
  {F K : Data N → ℝ}
open Hamiltonian

def Invariant (F : Data N → ℝ) :=
  ∀ ⦃p⦄, Safe p → ∀ g : Gauge N, F p = F (spinData g p)

def VectorRule (e : Link N) (H : Fin 3 → Data N → ℝ) :=
  ∀ ⦃p⦄, Safe p → ∀ (g : Gauge N) (j : Fin 3),
    H j p = ∑ i, (colorMatrix (g e.1)).mat i j * H i (spinData g p)

theorem Invariant.diff (h : Invariant F) (hf : Good F) (hp : Safe p)
    (g : Gauge N) (v : Data N) :
    fderiv ℝ F p v = fderiv ℝ F (spinData g p) (spinData g v) := by
  have he : F =ᶠ[𝓝 p] F ∘ spinData g := hp.eventually.mono fun _ hb => h hb g
  have hd := (hf.diff (hp.spin g)).hasFDerivAt.comp p (spinData g).hasFDerivAt
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  rfl

theorem Invariant.gradient (h : Invariant F) (hf : Good F) (e : Link N) :
    VectorRule e (fun j => leftD (e,j) F) := by
  intro p hp g j
  change leftD (e,j) F p = _
  rw [leftD,h.diff hf hp g,spin_direction,map_sum]
  simp only [map_smul,smul_eq_mul,leftD]

theorem VectorRule.trace {H : Fin 3 → Data N → ℝ} (h : VectorRule e H)
    (hh : ∀ i, Good (H i)) :
    Invariant (fun p => ∑ j, leftD (e,j) (H j) p) := by
  intro p hp g
  refine Eq.trans ?_ (color_contract (g e.1)
    (fun i l => leftD (e,l) (H i) (spinData g p)))
  refine sum_congr rfl fun j _ => ?_
  let c (i : Fin 3) := (colorMatrix (g e.1)).mat i j
  have hd := HasFDerivAt.sum (u := univ) (fun i _ =>
    (((hh i).diff (hp.spin g)).hasFDerivAt.comp p (spinData g).hasFDerivAt).const_smul (c i))
  have he : H j =ᶠ[𝓝 p] (fun q => ∑ i, c i • (H i ∘ spinData g) q) :=
    hp.eventually.mono fun _ hb => h hb g j
  rw [leftD,(hd.congr_of_eventuallyEq he).fderiv,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,spin_direction,
    map_sum,map_smul,smul_eq_mul,c,leftD]

theorem VectorRule.pair {H L : Fin 3 → Data N → ℝ} (h : VectorRule e H)
    (k : VectorRule e L) : Invariant (fun p => ∑ j, H j p * L j p) := by
  intro p hp g
  refine Eq.trans ?_ (color_contract (g e.1)
    (fun i l => H i (spinData g p) * L l (spinData g p)))
  refine sum_congr rfl fun j _ => ?_
  rw [h hp g j,k hp g j,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_sum (a := H i _)]
  exact congrArg _ (sum_congr rfl fun l _ => mul_left_comm _ _ _)

theorem seed_invariant (e : Link N) : Invariant (seed e) := by
  have h : VectorRule e (fun i => component (e,i)) :=
    fun _ hp g => hp.domain.spin_component g e
  intro p hp g
  exact congrArg (fun x => -(1/2:ℝ) * x) (h.trace (fun _ => component_good _) hp g)

theorem Invariant.lap (h : Invariant F) (hf : Good F) (e : Link N) :
    Invariant (layerLap F e) :=
  (h.gradient hf e).trace fun _ => hf.left _

theorem Invariant.pair (h : Invariant F) (k : Invariant K) (hf : Good F) (hk : Good K)
    (e : Link N) : Invariant (layerPair F K e) :=
  (h.gradient hf e).pair (k.gradient hk e)

theorem Invariant.first (h : Invariant F) (hf : Good F) : Invariant (firstTerm F) := by
  intro p hp g
  have ht : alongRate F p = alongRate F (spinData g p) := by
    apply ContinuousMap.ext
    intro t
    rw [hf.rate_at hp,hf.rate_at (hp.spin g),hp.domain.spin_pull,hp.domain.spin_speed]
    exact h.diff hf (hp.shorter t) g _
  rw [firstTerm,firstTerm,ht]

theorem Invariant.next (h : Invariant F) (hf : Good F) (n : ℕ) : Invariant (nextTerm n F) := by
  intro p hp g
  have ht : alongPath F p = alongPath F (spinData g p) := by
    apply ContinuousMap.ext
    intro t
    rw [hf.path_at hp,hf.path_at (hp.spin g),hp.domain.spin_pull]
    exact h (hp.shorter t) g
  rw [nextTerm,nextTerm,ht]

theorem layer_invariant (n : ℕ) (e : Link N) : Invariant (layers N n e) := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    cases n with
    | zero =>
      rw [layer_zero]
      exact (seed_invariant e).first (seed_good e)
    | succ n =>
      have hh (k : ℕ) (hk : k ≤ n) : Invariant (normalized (N := N) k) := by
        intro p hp g
        exact sum_congr rfl fun l _ => ih k (Nat.lt_succ_of_le hk) l hp g
      rw [layer_succ]
      refine Invariant.next ?_ (source_good (fun k _ => normalized_good k) e) n
      intro p hp g
      rw [source,source,(hh n le_rfl).lap (normalized_good n) e hp g]
      apply congrArg (fun x => (1/2:ℝ) * (layerLap (normalized n) e (spinData g p) + x))
      refine sum_congr rfl fun k hk => ?_
      exact (hh k (Nat.le_of_lt_succ (mem_range.mp hk))).pair (hh (n-k) (Nat.sub_le ..))
        (normalized_good _) (normalized_good _) e hp g

end KS.Microscopic.Path
