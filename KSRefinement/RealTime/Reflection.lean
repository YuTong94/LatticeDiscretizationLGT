import KSRefinement.RealTime.Samples

/-!
# Reflected products and the one-loop time modulus

The transfer identity includes products of up to 2m insertions within
one lattice. Only products of at most m are compared across lattices.
-/
noncomputable section
namespace KS.RealTime
open Real MeasureTheory
open scoped InnerProductSpace

variable {α X : Type} [MeasurableSpace X] {μ : Measure X} {F : Samples α X}
  {D δ K d u₀ : ℝ} {S : System α} {m : ℕ}

structure Transfer (S : System α) (F : Samples α X) (μ : Measure X) (m : ℕ) (D δ : ℝ) : Prop where
  domain : ∀ (l : EndList α) (a : α) (j : ℕ), Short δ D l → l.length < m → j*δ ≤ 2*D →
    S.L.Acts (j*δ:ℝ) (S.A a (S.vec δ l)) (S.vec δ ((a,j)::l))
  identity : ∀ l r, Short δ D l → Short δ D r → l.length ≤ m → r.length ≤ m →
    S.pair δ l r = (F.expect μ l r : ℂ)

def Increments (F : Samples α X) (μ : Measure X) (δ K d u₀ : ℝ) :=
  ∀ j : ℕ, 0 < j*δ → j*δ ≤ u₀ → ∀ a t,
    (∫ x, |F.read a t x - F.read a (t+j) x| ∂μ) ≤ K * modulus d (-log (j*δ))

variable [IsProbabilityMeasure μ]

theorem Transfer.unit (h : Transfer S F μ m D δ)
    {l : EndList α} (hl : Short δ D l) (hm : l.length ≤ m) : ‖S.vec δ l‖ ≤ 1 := by
  have H := h.identity _ _ hl hl hm hm
  have hh : ‖S.pair δ l l‖ ≤ 1 := by
    rw [H,Complex.norm_real,Real.norm_eq_abs]
    exact F.expect_unit μ l l
  rw [System.pair,inner_self_eq_norm_sq_to_K,norm_pow] at hh
  simp only [RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
  nlinarith

theorem Samples.translated {j : ℕ} {e : ℝ} (l r : EndList α) (a : α)
    (he : ∀ a t, (∫ x, |F.read a t x - F.read a (t+j) x| ∂μ) ≤ e) :
    |F.expect μ l ((a,0)::r) - F.expect μ l ((a,j)::r)| ≤ (r.length + 1 : ℝ)*e := by
  let v := (a,0)::r
  have hs := F.side_gap F (μ := μ) measurable_id 1 v 0 j he
  simp only [id_eq,zero_add,v,List.length_cons,Nat.cast_add,Nat.cast_one] at hs
  unfold expect
  rw [← integral_sub (F.test_integrable μ l _) (F.test_integrable μ l _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((F.test_integrable μ l _).sub (F.test_integrable μ l _)).abs
    ((Comparison.integrable_unit μ (F.side_meas 1 v 0) (F.side_unit _ _ _)).sub
      (Comparison.integrable_unit μ (F.side_meas 1 v j) (F.side_unit _ _ _))).abs ?_).trans hs)
  intro x
  change |F.test l ((a,0)::r) x - F.test l ((a,j)::r) x| ≤ |F.side 1 v 0 x - F.side 1 v j x|
  rw [test,test,← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (F.side_unit ..)).trans
  simp [v,side]

theorem Transfer.word_gap (h : Transfer S F μ m D δ) (hd : 0 < D)
    {l : EndList α} (hl : Short δ D l) (hm : l.length < m) (a : α)
    {j : ℕ} (hj : j*δ ≤ 2*D) {e : ℝ}
    (he : ∀ a t, (∫ x, |F.read a t x - F.read a (t+j) x| ∂μ) ≤ e) :
    let v := S.A a (S.vec δ l)
    |(⟪v,v⟫_ℂ).re - (⟪v,S.L.move (j*δ:ℝ) v⟫_ℂ).re| ≤ (l.length+1:ℝ)*e := by
  have h₀ := hl.cons (j := 0) (by simp; linarith) a
  have hs := hl.cons hj a
  have hm' : l.length+1 ≤ m := hm
  have ha := h.identity _ _ h₀ h₀ hm' hm'
  have hb := h.identity _ _ h₀ hs hm' hm'
  simp only [System.pair,System.vec_zero] at ha hb
  rw [System.vec] at hb
  dsimp only
  rw [ha,hb,Complex.ofReal_re,Complex.ofReal_re]
  exact Samples.translated _ _ _ he

/-- Equation (11) for an end vector of length k = l.length + 1. The
two increment bounds may be different at times u and 2u. -/
theorem Transfer.word_displacement (h : Transfer S F μ m D δ) (hd : 0 < D)
    {l : EndList α} (hl : Short δ D l) (hm : l.length < m) (a : α)
    {j : ℕ} (hj : j*δ ≤ D) {e e' : ℝ}
    (he : ∀ a t, (∫ x, |F.read a t x - F.read a (t+j) x| ∂μ) ≤ e)
    (he' : ∀ a t, (∫ x, |F.read a t x - F.read a (t+↑(2*j:ℕ)) x| ∂μ) ≤ e') :
    let v := S.A a (S.vec δ l)
    ‖v-S.L.move (j*δ:ℝ) v‖^2 ≤ 2*(l.length+1:ℝ)*e + (l.length+1:ℝ)*e' := by
  have hn : ((2*j:ℕ):ℝ)*δ = 2*(j*δ) := by push_cast; ring
  have h₁ : j*δ ≤ 2*D := by linarith
  have h₂ : ((2*j:ℕ):ℝ)*δ ≤ 2*D := by rw [hn]; linarith
  have g₁ := h.word_gap hd hl hm a h₁ he
  have g₂ := h.word_gap hd hl hm a h₂ he'
  let v := S.A a (S.vec δ l)
  have ha (k : ℕ) (hk : k*δ ≤ 2*D) : S.L.Acts (k*δ:ℝ) v (S.L.move (k*δ:ℝ) v) :=
    h.domain _ _ _ hl hm hk
  have hb := ha _ h₂
  rw [hn] at hb g₂
  dsimp only
  rw [(ha j h₁).reflection hb,two_mul,Complex.add_re,Complex.sub_re,Complex.add_re]
  linarith only [(abs_le.mp g₁).2,(abs_le.mp g₂).1]

private theorem modulus_square (x d : ℝ) : modulus (2*d) x = (modulus d x)^2 := by
  unfold modulus
  rw [sq,← Real.exp_add]
  congr 1
  ring

theorem Transfer.endpoint (h : Transfer S F μ m D δ) (hd : 0 < D) (hgrid : OnGrid δ (2*D))
    (hk : 0 ≤ K) (hc : 0 < d) (hu : u₀ ≤ 1) (inc : Increments F μ δ K (2*d) u₀) :
    EndpointControl S m D δ (3*m*K+1) d u₀ := by
  intro l a hl hm
  let v := S.A a (S.vec δ l)
  have hact (j : ℕ) (hj : j*δ ≤ 2*D) :
      S.L.Acts (j*δ:ℝ) v (S.L.move (j*δ:ℝ) v) ∧ ‖S.L.move (j*δ:ℝ) v‖ ≤ 1 :=
    ⟨h.domain _ a j hl hm hj,h.unit (hl.cons hj a) hm⟩
  constructor
  · obtain ⟨n,hn⟩ := hgrid
    have he := hact n hn.ge
    rw [← hn] at he
    exact ⟨(S.contract _ _).trans (h.unit hl hm.le),he.1,he.2⟩
  intro j hj hj' hsmall
  obtain ⟨h₁,h₁'⟩ := hact j (by linarith)
  refine ⟨h₁,?_,h₁'⟩
  have hn : ((2*j:ℕ):ℝ)*δ = 2*(j*δ) := by push_cast; ring
  let b := modulus d (-log (2*(j*δ)))
  have hb : 0 < b := exp_pos _
  have hgap (k : ℕ) (h0 : 0 < k*δ) (h2 : k*δ ≤ 2*(j*δ)) :
      ∀ a t, (∫ x, |F.read a t x - F.read a (t+k) x| ∂μ) ≤ K*b^2 := by
    intro r t
    refine (inc k h0 (h2.trans hsmall) r t).trans (mul_le_mul_of_nonneg_left ?_ hk)
    unfold b
    rw [← modulus_square]
    have hlog := log_nonpos (by positivity) (hsmall.trans hu)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (rpow_le_rpow (neg_nonneg.mpr hlog) (neg_le_neg (log_le_log h0 h2)) kappa_pos.le)
      (by linarith))
  have hs : ‖v-S.L.move (j*δ:ℝ) v‖^2 ≤ 3*m*K*b^2 := by
    refine (h.word_displacement hd hl hm a hj' (hgap j hj (by linarith))
      (hgap (2*j) (by rw [hn]; positivity) hn.le)).trans ?_
    have hle : (l.length+1:ℝ) ≤ m := by exact_mod_cast (show l.length+1 ≤ m from hm)
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ K*b^2 by positivity)]
  change ‖v-S.L.move (j*δ:ℝ) v‖ ≤ (3*m*K+1)*b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg b))
  nlinarith only [sq_nonneg (3*(m:ℝ)*K),show 0 ≤ 3*(m:ℝ)*K by positivity]

/-- Assemble the three scalar inputs to continuation. The two probability
spaces, spectra and insertion operators can be different. -/
theorem Transfer.data {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : System α} {G : Samples α Y} {e : ℝ}
    (h : Transfer S F μ m D δ) (h' : Transfer P G ν m D δ)
    (hd : 0 < D) (hgrid : OnGrid δ (2*D)) (hk : 0 ≤ K) (hc : 0 < d) (hu : u₀ ≤ 1)
    (inc : Increments F μ δ K (2*d) u₀) (inc' : Increments G ν δ K (2*d) u₀)
    (cmp : ∀ l r : EndList α, l.length+r.length ≤ m → |F.expect μ l r - G.expect ν l r| ≤ e) :
    Data S P m D δ (3*m*K+1) d u₀ e := by
  refine ⟨?_,h.endpoint hd hgrid hk hc hu inc,h'.endpoint hd hgrid hk hc hu inc'⟩
  intro l r ha hb hm
  have h₁ : l.length ≤ m := by omega
  have h₂ : r.length ≤ m := by omega
  rw [h.identity _ _ ha hb h₁ h₂,h'.identity _ _ ha hb h₁ h₂,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact cmp l r hm

end KS.RealTime
