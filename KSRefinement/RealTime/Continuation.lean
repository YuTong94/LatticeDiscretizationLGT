import KSRefinement.RealTime.Regulator

/-!
# Uniform continuation for ordered products of any fixed length

Each induction step removes the two outside gaps. A word of even size
ends at the empty word, one of odd size at a single insertion. In the
even case the last pair represents one gap split into two pieces.
-/
noncomputable section
namespace KS.RealTime
open Real Filter
open scoped InnerProductSpace

variable {α : Type} {m q : ℕ} {D T δ x C c d K p u₀ : ℝ} {S P : System α}

def EndpointControl (S : System α) (m : ℕ) (D δ K d u₀ : ℝ) : Prop :=
  ∀ (l : EndList α) (a : α), Short δ D l → l.length < m →
    S.L.Ready D (S.A a (S.vec δ l)) ∧
    ∀ j : ℕ, 0 < j*δ → j*δ ≤ D → 2*(j*δ) ≤ u₀ →
      S.Displacement (j*δ) (K * modulus d (-log (2*(j*δ)))) (S.A a (S.vec δ l))

def GridBound (S P : System α) (m : ℕ) (D δ e : ℝ) : Prop :=
  ∀ l r, Short δ D l → Short δ D r → l.length + r.length ≤ m →
    ‖S.pair δ l r - P.pair δ l r‖ ≤ e

structure Data (S P : System α) (m : ℕ) (D δ K d u₀ e : ℝ) : Prop where
  base : GridBound S P m D δ e
  left : EndpointControl S m D δ K d u₀
  right : EndpointControl P m D δ K d u₀

theorem System.Displacement.mono {u e e' : ℝ} {x : S.H}
    (h : S.Displacement u e x) (he : e ≤ e') : S.Displacement u e' x :=
  ⟨h.1,h.2.1.trans he,h.2.2⟩

private theorem control_at {j : ℕ} (h : EndpointControl S m D δ K d u₀)
    (choice : Choice D T δ C c d u₀ x j) (hk : 0 ≤ K)
    (l : EndList α) (a : α) (hl : Short δ D l) (hm : l.length < m) :
    S.L.Ready D (S.A a (S.vec δ l)) ∧
      S.Displacement (j*δ) (K * modulus (shrink d) (log x)) (S.A a (S.vec δ l)) := by
  obtain ⟨hx,he⟩ := h l a hl hm
  have hu := choice.window.pos
  exact ⟨hx,(he j hu choice.window.small choice.short).mono
    (mul_le_mul_of_nonneg_left (choice.boundary _ (by positivity) le_rfl) hk)⟩

def ComparisonAt (S P : System α) (m q : ℕ) (D T δ e : ℝ) : Prop :=
  ∀ (w : Word α) (l r : EndList α), Short δ D l → Short δ D r →
    w.size/2 = q → w.size + l.length + r.length ≤ m → w.within T →
    ‖S.mixed δ l r w - P.mixed δ l r w‖ ≤ e

theorem GridBound.initial {e : ℝ} (h : GridBound S P m D δ e) (hD : 0 < D) :
    ComparisonAt S P m 0 D T δ e := by
  intro w l r hl hr hq hm _
  cases w with
  | empty =>
    exact h l r hl hr (by simpa [Word.size] using hm)
  | one a =>
    have H := h l ((a,0)::r) hl (hr.cons (by simp; linarith) a)
      (by simp only [Word.size] at hm; simp only [List.length_cons]; omega)
    simpa only [System.pair,System.vec_zero,System.mixed,System.core] using H
  | wrap a t w s b =>
    simp only [Word.size] at hq
    omega

theorem comparison_step {j : ℕ} (h : Choice D T δ C c d u₀ x j)
    (hK : 0 ≤ K) (hS : EndpointControl S m D δ K d u₀)
    (hP : EndpointControl P m D δ K d u₀)
    (prev : ComparisonAt S P m q D T δ (C*modulus c x)) :
    ComparisonAt S P m (q+1) D T δ ((4*K+8)*modulus (shrink d) (log x)) := by
  intro w l r hl hr hq hm ht
  cases w with
  | empty | one => simp [Word.size] at hq
  | wrap a t w s b =>
    simp only [Word.size] at hm hq
    obtain ⟨xt,yt,hw⟩ := ht
    obtain ⟨hx,dx⟩ := control_at hS h hK l a hl (by omega)
    obtain ⟨hy,dy⟩ := control_at hS h hK r b hr (by omega)
    obtain ⟨ha,da⟩ := control_at hP h hK l a hl (by omega)
    obtain ⟨hb,db⟩ := control_at hP h hK r b hr (by omega)
    rw [← S.two_real,← P.two_real]
    refine (continue_pair w hx hy ha hb dx dy da db h.window xt yt ?_).trans ?_
    · intro i hi k hk
      rw [S.two_grid,P.two_grid]
      exact (prev w _ _ (hl.cons hi.le a) (hr.cons hk.le b) (by omega)
        (by simp only [List.length_cons]; omega) hw).trans h.start
    · linarith only [h.finish]

theorem continuation (α : Type) (m q : ℕ)
    (hD : 0 < D) (ht : 0 ≤ T) (hu₀ : 0 < u₀)
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hK : 0 ≤ K) (hp : 0 < p) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (δ : ℝ) (S P : System α), 0 < δ → δ ≤ exp (-p*x) →
      Data S P m D δ K d u₀ (C*modulus c x) →
      ComparisonAt S P m q D T δ (A*modulus b (logs q x)) := by
  induction q with
  | zero =>
    exact ⟨C,c,hC,hc,Eventually.of_forall fun _ _ _ _ _ _ h => h.base.initial hD⟩
  | succ q ih =>
    obtain ⟨A,b,hA,hb,he⟩ := ih
    refine ⟨4*K+8,shrink d,by positivity,shrink_pos hd,?_⟩
    filter_upwards [he,logs_le q,(logs_top q).eventually
      (choose_regulator hD ht hu₀ hA hb hd hp)] with x hprev hx hu δ S P hδ hfine h
    obtain ⟨_,hj⟩ := hu δ hδ (hfine.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hp.le))))
    rw [logs_succ]
    exact comparison_step hj hK h.left h.right (hprev _ S P hδ hfine h)

/-- The estimate for every prescribed order and point of the time box. -/
theorem ordered (α : Type) (m : ℕ)
    (hD : 0 < D) (ht : 0 ≤ T) (hu₀ : 0 < u₀)
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hK : 0 ≤ K) (hp : 0 < p) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (δ : ℝ) (S P : System α), 0 < δ → δ ≤ exp (-p*x) →
      Data S P m D δ K d u₀ (C*modulus c x) →
      ∀ l : List (α × ℝ), l.length = m → InWindow T l →
        ‖S.correlation l - P.correlation l‖ ≤ A*modulus b (logs (m/2) x) := by
  obtain ⟨A,b,hA,hb,h⟩ := continuation α m (m/2) hD (show 0 ≤ 2*T by positivity)
    hu₀ hC hc hd hK hp
  refine ⟨A,b,hA,hb,?_⟩
  filter_upwards [h] with x hx δ S P hδ hf H l hm hl
  obtain ⟨w,_,_,he,hw,_,_,hS⟩ := decompose ht l hl
  rw [System.correlation_core (hS S) δ,System.correlation_core (hS P) δ]
  exact hx _ S P hδ hf H w [] [] (by simp [Short]) (by simp [Short])
    (by rw [he,hm]) (by simp [he,hm]) hw

end KS.RealTime
