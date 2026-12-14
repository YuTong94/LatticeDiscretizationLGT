import KSRefinement.ClusterFormula

/-!
# The product bound for an arbitrary finite connected collection

Connectivity means that every nontrivial cut of the factors is crossed
by a shared location. The construction grows the set of processed
vertices one vertex at a time. Cycles, repeated slots, and higher-valence
locations are allowed.
-/

noncomputable section
namespace KS.Cluster
open Finset
open scoped Classical

variable {X V K : Type} (I : V → Type)

structure Network (I : V → Type) (K : Type) where
  leg : ∀ v, I v → K
  cover : ∀ k, ∃ v i, leg v i = k
  connected : ∀ s : Finset V, s.Nonempty → (∃ v, v ∉ s) →
    ∃ v, v ∉ s ∧ ∃ w ∈ s, ∃ i j, leg v i = leg w j

namespace Network
variable {I} (M : Network I K)

def Uses (s : Finset V) (k : K) := ∃ v ∈ s, ∃ i, M.leg v i = k
abbrev Used (s : Finset V) := {k : K // M.Uses s k}

def place (s : Finset V) (v : V) (hv : v ∈ s) (i : I v) : M.Used s :=
  ⟨M.leg v i,v,hv,i,rfl⟩

def enlarge (s : Finset V) (v : V) (k : M.Used s) : M.Used (insert v s) := by
  refine ⟨k.val,?_⟩
  obtain ⟨w,hw,i,he⟩ := k.property
  exact ⟨w,mem_insert_of_mem hw,i,he⟩

theorem overlap (s : Finset V) (v : V) (h : ∃ w ∈ s, ∃ i j, M.leg v i = M.leg w j) :
    Overlap (M.place (insert v s) v (mem_insert_self _ _)) (M.enlarge s v) := by
  constructor
  · rintro ⟨k,w,hw,i,he⟩
    rcases mem_insert.mp hw with rfl|hw
    · exact Or.inl ⟨i,Subtype.ext he⟩
    exact Or.inr ⟨M.place s w hw i,Subtype.ext he⟩
  obtain ⟨w,hw,i,j,he⟩ := h
  exact ⟨i,M.place s w hw j,Subtype.ext he⟩

variable [Fintype K] [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
  (D : Distance X) (μ : ℝ)

def product (s : Finset V) (f : Factors D μ I) : Array X K :=
  fun x => ∏ v ∈ s, (f v).val (x ∘ M.leg v)

private def Built (s : Finset V) : Prop :=
  ∃ _h : Nonempty (M.Used s), ∃ P : Formula D μ I (M.Used s),
    (∀ f x, (P.run f).val (x ∘ Subtype.val) = M.product D μ s f x) ∧
    ∀ f, ‖P.run f‖ ≤ ∏ v ∈ s, ‖f v‖

variable {μ}

private theorem start (hm : 0 ≤ μ) (v : V) : M.Built D μ {v} := by
  let u := M.place {v} v (mem_singleton_self _)
  have hu : Function.Surjective u := by
    rintro ⟨k,w,hw,i,hi⟩
    obtain rfl := mem_singleton.mp hw
    exact ⟨i,Subtype.ext hi⟩
  letI : Nonempty (M.Used {v}) := Nonempty.map u inferInstance
  let P := Formula.atom D μ I v
  refine ⟨inferInstance,P.restrict hm hu,fun f x => ?_,fun f => ?_⟩
  · rw [product,prod_singleton]
    rfl
  rw [prod_singleton]
  exact P.restrict_bound hm hu f

private theorem grow (hm : 0 ≤ μ) {s : Finset V} (hs : M.Built D μ s)
    (v : V) (hv : v ∉ s) (h : ∃ w ∈ s, ∃ i j, M.leg v i = M.leg w j) :
    M.Built D μ (insert v s) := by
  obtain ⟨hne,Q,hQ,hb⟩ := hs
  letI : Nonempty (M.Used (insert v s)) := Nonempty.map (M.enlarge s v) hne
  let P := Formula.atom D μ I v
  have ho := M.overlap s v h
  refine ⟨inferInstance,P.join Q hm ho,fun f x => ?_,fun f => ?_⟩
  · rw [product,prod_insert hv]
    exact congrArg ((f v).val (x ∘ M.leg v) * ·) (hQ f x)
  rw [prod_insert hv]
  exact (P.join_bound Q hm ho f).trans (mul_le_mul_of_nonneg_left (hb f) (norm_nonneg _))

variable [Fintype V] [Nonempty V]

private theorem all (hm : 0 ≤ μ) : M.Built D μ univ := by
  have aux (n : ℕ) (hn : n+1 ≤ Fintype.card V) :
      ∃ s : Finset V, s.card = n+1 ∧ M.Built D μ s := by
    induction n with
    | zero =>
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨{v},card_singleton _,M.start D hm v⟩
    | succ n ih =>
      obtain ⟨s,hc,hs⟩ := ih (by omega)
      have ne : ∃ v, v ∉ s := by
        by_contra! hh
        have he : s = univ := eq_univ_iff_forall.mpr hh
        rw [he,card_univ] at hc
        omega
      obtain ⟨v,hv,h⟩ := M.connected s (card_pos.mp (by omega)) ne
      exact ⟨insert v s,by rw [card_insert_of_not_mem hv,hc],M.grow D hm hs v hv h⟩
  have he := Nat.sub_add_cancel (Fintype.card_pos (α := V))
  obtain ⟨s,hc,hs⟩ := aux (Fintype.card V-1) he.le
  rwa [eq_univ_of_card s (hc.trans he)] at hs

variable [Nonempty K]

/-- A single expression realizes the product simultaneously on all
arrays, with its exact multiplicative cost. -/
theorem formula (hm : 0 ≤ μ) :
    ∃ P : Formula D μ I K, (∀ f, (P.run f).val = M.product D μ univ f) ∧
      ∀ f, ‖P.run f‖ ≤ ∏ v, ‖f v‖ := by
  obtain ⟨hne,P,hP,hb⟩ := M.all D hm
  have h : Function.Surjective (Subtype.val : M.Used univ → K) := by
    intro k
    obtain ⟨v,i,he⟩ := M.cover k
    exact ⟨⟨k,v,mem_univ _,i,he⟩,rfl⟩
  exact ⟨P.restrict hm h,fun f => funext (hP f),fun f =>
    (P.restrict_bound hm h f).trans (hb f)⟩

variable {L : Type} [Fintype L] [Nonempty L]

theorem contraction (hm : 0 ≤ μ) (out : L → K) :
    ∃ P : Formula D μ I L, (∀ f, (P.run f).val = contract out (M.product D μ univ f)) ∧
      ∀ f, ‖P.run f‖ ≤ ∏ v, ‖f v‖ := by
  obtain ⟨P,hP,hb⟩ := M.formula D hm
  refine ⟨P.keep hm out,fun f => ?_,fun f => (P.keep_bound hm out f).trans (hb f)⟩
  rw [← hP]
  rfl

theorem estimate (hm : 0 ≤ μ) (out : L → K) (f : ∀ v, Array X (I v))
    (A : V → ℝ) (h : ∀ v, Bound D μ (f v) (A v)) :
    let F : Array X K := fun x => ∏ v, f v (x ∘ M.leg v)
    (∀ y, Summable (select out F y)) ∧ Bound D μ (contract out F) (∏ v, A v) := by
  obtain ⟨P,hP,hb⟩ := M.formula D hm
  let g : Factors D μ I := fun v => Kernel.mk _ (h v)
  have hh : Bound D μ (M.product D μ univ g) (∏ v, A v) := by
    rw [← hP]
    apply (P.run g).bounded.mono
    exact (hb g).trans (prod_le_prod (fun _ _ => norm_nonneg _) fun v _ =>
      Kernel.norm_le (h v))
  exact ⟨hh.select_sum hm out (Classical.choice ‹Nonempty L›),hh.contract hm out⟩

theorem local_rule (hm : 0 ≤ μ) (out : L → K) {S : Block.Schedule}
    {d : Iteration.Degree 5} (f : Block.Rule d (Factors D μ I))
    (h : ∀ v, Block.Local S (d := d) (fun i z => f i z v)) :
    ∃ g : Block.Rule d (Kernel D μ L), Block.Local S g ∧
      ∀ i z, (g i z).val = contract out (M.product D μ univ (f i z)) := by
  obtain ⟨P,hP,_⟩ := M.contraction D hm out
  exact ⟨_,P.controlled f h,fun i z => hP (f i z)⟩

end Network
end KS.Cluster
