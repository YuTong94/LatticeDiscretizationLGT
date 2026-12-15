import KSRefinement.TangentDensity

/-!
# Reading the leading Taylor coefficient from a rescaled limit

A finite limit of the quotient by the nth power forces all lower
terms of the Taylor polynomial to vanish. Apply this to functions
on a line and to the difference of two smooth background roots.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology
variable {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} {a : ℝ}

theorem taylor_quotient (h : Tendsto (fun t => taylorWithinEval f n s 0 t / t^n)
    (𝓝[≠] (0:ℝ)) (𝓝 a)) :
    (n.factorial:ℝ)⁻¹ * iteratedDerivWithin n f s 0 = a ∧
    ∀ t, taylorWithinEval f n s 0 t = t^n * a := by
  induction n generalizing a with
  | zero =>
    have hh : f 0 = a := by simpa using h
    simp [hh]
  | succ n ih =>
    let b := ((n+1).factorial:ℝ)⁻¹ * iteratedDerivWithin (n+1) f s 0
    have he (t : ℝ) :
        taylorWithinEval f (n+1) s 0 t = taylorWithinEval f n s 0 t + t^(n+1)*b := by
      rw [taylorWithinEval_succ,sub_zero,smul_eq_mul]
      unfold b
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hl : Tendsto (fun t => taylorWithinEval f n s 0 t / t^n)
        (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have h' := ht.mul (h.sub (tendsto_const_nhds (x := b)))
      rw [zero_mul] at h'
      refine h'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht'
      have hn : t ≠ 0 := ht'
      rw [he]
      field_simp
      ring
    have hn (t : ℝ) : taylorWithinEval f (n+1) s 0 t = t^(n+1)*b := by
      rw [he,(ih hl).2 t,mul_zero,zero_add]
    have hb : b = a := by
      refine tendsto_nhds_unique (tendsto_const_nhds (x := b)) (h.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht'
      rw [hn,mul_div_cancel_left₀ _ (pow_ne_zero _ (show t ≠ 0 from ht'))]
    exact ⟨hb,fun t => by rw [hn,hb]⟩

theorem leading_line (hf : ContDiffAt ℝ n f 0)
    (h : Tendsto (fun t => f t / t^n) (𝓝[≠] (0:ℝ)) (𝓝 a)) :
    (n.factorial:ℝ)⁻¹ * iteratedDeriv n f 0 = a := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  let s := Metric.ball (0:ℝ) r
  have hs : (0:ℝ) ∈ s := Metric.mem_ball_self hr
  have hd : ContDiffOn ℝ n f s := fun y hy => (hh hy).contDiffWithinAt
  have he := Real.taylor_tendsto (convex_ball 0 r) hs hd
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at he
  have ht := h.sub (he.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  simp only [sub_zero,sub_div,sub_sub_cancel] at ht
  have hi := (taylor_quotient ht).1
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rwa [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hs] at hi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℝ}

theorem leading_ray (hf : ContDiffAt ℝ n F 0) (x : E)
    (h : Tendsto (fun t : ℝ => F (t • x) / t^n) (𝓝[≠] 0) (𝓝 a)) :
    (n.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ n F 0 (fun _ => x) = a := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hf' : ContDiffAt ℝ n F (L 0) := by rwa [map_zero]
  have he := leading_line (hf'.comp 0 L.contDiff.contDiffAt) h
  rw [iteratedDeriv_eq_iteratedFDeriv,Trial.pullback_at L hf',map_zero] at he
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using he

theorem leading_difference (hf : ContDiffAt ℝ n F 0) (hg : ContDiffAt ℝ n G 0) (x : E)
    (h : Tendsto (fun t : ℝ => (F (t • x) - G (t • x)) / t^n) (𝓝[≠] 0) (𝓝 a)) :
    (n.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ n F 0 (fun _ => x) -
      (n.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ n G 0 (fun _ => x) = a := by
  have he := leading_ray (hf.sub hg) x h
  have hh := iteratedFDeriv_add_apply' (hf.sub hg) hg
  simp only [sub_add_cancel] at hh
  rw [hh,ContinuousMultilinearMap.add_apply,mul_add,add_sub_cancel_right]
  exact he

end KS.Smooth
