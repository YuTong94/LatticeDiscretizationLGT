import KSRefinement.HeatSeries
import KSRefinement.HeatMaximum

/-!
# Heat evolution on the algebraic span

Both the span itself and its preimage under 1 + H consist of classical
solutions. We use the latter fact to approximate general test functions
in the graph norm.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Filter Topology

variable {N : ℕ} [NeZero N] {G a : ℝ} {hG : 0 < G} (B : Family N hG a)

structure ClassicalPair (f h : CF N) : Prop where
  graph : Graph G a f h
  solves : (model N hG a).R (liftC N (f+h)) = liftC N f
  solution : Solution G a (fun s => B.S s f) (fun s => B.S s h)

namespace ClassicalPair
variable {B} {f g h k : CF N}

theorem add (hf : B.ClassicalPair f h) (hg : B.ClassicalPair g k) :
    B.ClassicalPair (f+g) (h+k) := by
  refine ⟨hf.graph.add hg.graph,?_,?_⟩
  · rw [show f + g + (h+k) = (f+h) + (g+k) by abel,map_add,map_add,hf.solves,hg.solves,
      map_add]
  simpa only [map_add,Pi.add_def] using hf.solution.add hg.solution

theorem smul (hf : B.ClassicalPair f h) (c : ℂ) :
    B.ClassicalPair (c • f) (c • h) := by
  refine ⟨hf.graph.smul c,?_,?_⟩
  · rw [← smul_add,map_smul,map_smul,hf.solves,map_smul]
  simpa only [map_smul,Pi.smul_def] using hf.solution.smul c

theorem zero : B.ClassicalPair 0 0 := by
  refine ⟨Graph.zero,by simp,?_⟩
  simp only [map_zero]
  refine ⟨continuousOn_const,fun _ _ => Graph.zero,fun t _ U => ?_⟩
  simp only [ContinuousMap.zero_apply,neg_zero]
  exact hasDerivAt_const _ _

end ClassicalPair

theorem eigen_pair (i : ℕ) : B.ClassicalPair (B.φ i) ((B.energy i:ℂ) • B.φ i) := by
  have hi := Graph.eigen (B.represents i)
  refine ⟨hi,?_,⟨?_,?_,?_⟩⟩
  · rw [map_add,map_smul,B.lift]
    simpa only [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul] using (B.state i).solve
  · have hc : Continuous (fun t : ℝ => (exp (-t*B.energy i) : ℂ) • B.φ i) :=
      (Complex.continuous_ofReal.comp
        ((continuous_id.neg.mul continuous_const).rexp)).smul continuous_const
    exact hc.continuousOn.congr fun t ht => B.diagonal_action ht i
  · intro t ht
    rw [map_smul,B.diagonal_action ht.le,smul_comm (B.energy i : ℂ)]
    exact hi.smul _
  intro t ht U
  have hd := ((((hasDerivAt_id' t).neg.mul_const (B.energy i)).exp.ofReal_comp).mul_const
    (B.φ i U))
  apply (hd.congr_of_eventuallyEq ?_).congr_deriv
  · rw [map_smul,B.diagonal_action ht.le]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_one]
    ring
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [B.diagonal_action (le_of_lt hs)]
  rfl

theorem band_pair {f : CF N} (hf : f ∈ B.band) : ∃ h, B.ClassicalPair f h := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,B.eigen_pair i⟩
  | zero => exact ⟨_,ClassicalPair.zero⟩
  | add _ _ _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,ha.add hb⟩
  | smul c _ _ a =>
    obtain ⟨_,ha⟩ := a
    exact ⟨_,ha.smul c⟩

theorem band_solve {g : CF N} (hg : g ∈ B.band) :
    ∃ f h, B.ClassicalPair f h ∧ f+h = g := by
  induction hg using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    let c := 1 + (B.energy i : ℂ)
    have hn : c ≠ 0 := by
      have he := B.nonneg i
      unfold c
      exact_mod_cast (by positivity : (1:ℝ)+B.energy i ≠ 0)
    refine ⟨_,_,(B.eigen_pair i).smul c⁻¹,?_⟩
    have he : B.φ i + (B.energy i:ℂ) • B.φ i = c • B.φ i := by
      unfold c
      rw [add_smul,one_smul]
    rw [← smul_add,he,inv_smul_smul₀ hn]
  | zero => exact ⟨_,_,ClassicalPair.zero,add_zero _⟩
  | add _ _ _ _ a b =>
    obtain ⟨_,_,ha,rfl⟩ := a
    obtain ⟨_,_,hb,rfl⟩ := b
    exact ⟨_,_,ha.add hb,by abel⟩
  | smul c _ _ a =>
    obtain ⟨_,_,ha,rfl⟩ := a
    exact ⟨_,_,ha.smul c,(smul_add _ _ _).symm⟩

theorem induction_on {P : CF N → Prop} (f : CF N)
    (hc : IsClosed {x | P x}) (hp : ∀ x ∈ B.band, P x) : P f :=
  closure_minimal (show (B.band : Set (CF N)) ⊆ {x | P x} from fun _ hx => hp _ hx)
    hc (B.dense f)

theorem op_ext {T R : CF N →L[ℂ] CF N} (h : ∀ i, T (B.φ i) = R (B.φ i)) :
    T = R := by
  apply ContinuousLinearMap.ext
  intro f
  refine B.induction_on f (isClosed_eq T.continuous R.continuous) fun g hg => ?_
  induction hg using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨i,rfl⟩ := h'
    exact h _
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ _ a => rw [map_smul,map_smul,a]

end KS.Hamiltonian.Poly.Family
