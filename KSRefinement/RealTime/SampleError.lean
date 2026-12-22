import KSRefinement.RealTime.PairSamples

/-!
# The accumulated error for a sequence of sample counts

In the list ns the first degree is used on the outside. A sample error at
position j is multiplied only by the costs at positions strictly before j.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Filter Topology
variable {α : Type} {S P : System α} {m : ℕ} {D T δ K d u₀ e : ℝ}

def accumulated (K d : ℝ) (ns : List ℕ) :=
  ∑ j : Fin ns.length, exp (82 * (ns.take j.val).sum) * eta K d (ns.get j)

def total (K d e : ℝ) (ns : List ℕ) :=
  6*accumulated K d ns + exp (82*ns.sum)*e

theorem total_nil (K d e : ℝ) : total K d e [] = e := by simp [total,accumulated]

theorem total_cons (K d e : ℝ) (n : ℕ) (ns : List ℕ) :
    total K d e (n::ns) = 6*eta K d n + exp (82*n)*total K d e ns := by
  have h : accumulated K d (n::ns) = eta K d n + exp (82*n)*accumulated K d ns := by
    unfold accumulated
    refine (Fin.sum_univ_succ (fun i : Fin (ns.length+1) =>
      exp (82*((n::ns).take i.val).sum) * eta K d ((n::ns).get i))).trans ?_
    rw [Finset.mul_sum]
    simp only [Fin.val_zero,List.take_zero,List.sum_nil,Nat.cast_zero,mul_zero,exp_zero,
      List.get_cons_zero,one_mul,Fin.val_succ,List.take_succ_cons,List.sum_cons,
      Nat.cast_add,mul_add,Real.exp_add,mul_assoc]
    rfl
  rw [total,total,h,List.sum_cons,Nat.cast_add,mul_add (82:ℝ),Real.exp_add]
  ring

theorem total_nonneg (hk : 0 ≤ K) (he : 0 ≤ e) (d : ℝ) (ns : List ℕ) :
    0 ≤ total K d e ns := by
  induction ns with
  | nil => rwa [total_nil]
  | cons n ns ih =>
    rw [total_cons]
    exact add_nonneg (mul_nonneg (by norm_num) (eta_nonneg hk _ _)) (mul_nonneg (exp_pos _).le ih)

theorem compare_samples (hD : 0 < D) (ht : 0 ≤ T) (hk : 0 ≤ K)
    (hd : 0 < d) (hu₀ : 0 < u₀) :
    ∃ N₀ : ℕ, ∀ (ns : List ℕ) {δ e : ℝ}, 0 < δ → 0 ≤ e →
      (∀ n ∈ ns, N₀ ≤ n ∧ n*δ ≤ resolution D) → ∀ {α : Type} (S P : System α) (m : ℕ),
      Data S P m D δ K d u₀ e →
      ComparisonAt S P m ns.length D T δ (total K d e ns) := by
  obtain ⟨N₀,h⟩ := eventually_atTop.mp ((endpoint_samples hD ht hk hd hu₀).and
    ((eta_zero K hd).eventually (ge_mem_nhds zero_lt_one)))
  refine ⟨N₀,?_⟩
  intro ns δ e hδ he hns α S P m H
  induction ns with
  | nil =>
    rw [total_nil]
    exact H.base.initial hD
  | cons n ns ih =>
    obtain ⟨h₀,hgrid⟩ := hns n (List.mem_cons_self ..)
    obtain ⟨h₁,h₂⟩ := h n h₀
    obtain ⟨F,hf⟩ := h₁ δ hδ hgrid
    rw [total_cons,List.length_cons]
    exact F.compare hD (total_nonneg hk he d ns) h₂ H.left H.right
      (hf _ _ H.left) (hf _ _ H.right) (ih fun j hj => hns j (List.mem_cons_of_mem _ hj))

/-- Equation (13), with the explicit prefix sum of all earlier degrees
and the complete sum of the degrees multiplying the grid error. -/
theorem total_error (hD : 0 < D) (ht : 0 ≤ T) (hk : 0 ≤ K)
    (hd : 0 < d) (hu₀ : 0 < u₀) :
    ∃ N₀ : ℕ, ∀ (ns : List ℕ) {δ e : ℝ}, 0 < δ → 0 ≤ e →
      (∀ n ∈ ns, N₀ ≤ n ∧ n*δ ≤ resolution D) → ∀ {α : Type} (S P : System α) (m : ℕ),
      ns.length = m/2 → Data S P m D δ K d u₀ e →
      ∀ l : List (α × ℝ), l.length = m → InWindow T l →
        ‖S.correlation l - P.correlation l‖ ≤
          6*(∑ j : Fin ns.length, exp (82 * (ns.take j.val).sum) * eta K d (ns.get j)) +
            exp (82*ns.sum)*e := by
  obtain ⟨N₀,ha⟩ := compare_samples hD (show 0 ≤ 2*T by positivity) hk hd hu₀
  refine ⟨N₀,?_⟩
  intro ns δ e hδ he hns α S P m hn H l hm hl
  obtain ⟨w,_,_,hw,hT,_,_,hs⟩ := decompose ht l hl
  rw [System.correlation_core (hs S) δ,System.correlation_core (hs P) δ]
  exact ha ns hδ he hns S P m H w [] [] (by simp [Short]) (by simp [Short])
    (by rw [hw,hm,hn]) (by simp [hw,hm]) hT

end KS.RealTime.Sampling
