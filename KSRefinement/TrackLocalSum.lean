import KSRefinement.TrackCompareSum

/-!
# Locality of a left derivative of an extensive sum

The derivative is marked at the link where it is taken. This
operation is used twice in each Laplacian of the transport recursion.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}
variable {v : Quat}

def sumD (i : Fin 2) (j : Fin 3) (F : SiteFn) : SiteFn :=
  fun N _ x => leftD ((x,i),j) (sumSites F N)

theorem RegularSites.sumD_eq (h : RegularSites F) (hp : Safe p) (x : Vertex N)
    (i : Fin 2) (j : Fin 3) :
    sumD i j F N x p = ∑ z, leftD ((x,i),j) (F N z) p := by
  unfold sumD leftD sumSites
  rw [fderiv_sum (fun z _ => (h N z).diff hp),ContinuousLinearMap.sum_apply]

theorem Local.left_far (h : Local F) (hr : Room r) :
    ∃ η C, 0 < η ∧ 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : Data N), Zone r p →
      ∀ (x z : Vertex N) (i : Fin 2) (j : Fin 3),
        |leftD ((x,i),j) (F N z) p| ≤ C * exp (-η * span z x) := by
  obtain ⟨η,C,hη,hc,hf⟩ := h.far hr
  have hc' := zero_le_one.trans hc
  refine ⟨η,2*C,hη,by linarith,?_⟩
  intro N _ p hp x z i j
  have hh : ‖column (F N z) (x,i) p‖ ≤ C * exp (-η * span z x) :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      fun v hv => hf N p hp z (x,i) v hv.le
  have hu : ‖Axial.gen j * p.2.1 (x,i)‖ ≤ 2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Axial.gen_norm _)).trans
      (hp.within.terminal_le _)
  rw [column_left,← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    ((mul_le_mul hh hu (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem Match.inner_derivative (h : Match x y R p q) (hp : Zone r p) (hq : Zone r q)
    (hR : 0 ≤ R) (hf : Fits N M R) (hd : DirectionDecay F r η C)
    (hz : span x z ≤ R/2) (i : Fin 2) (j : Fin 3) :
    |leftD ((x,i),j) (F N z) p - leftD ((y,i),j) (F M (align x y z)) q| ≤
      C * exp (-η * (R/2)) := by
  have hl : ‖displacement x z‖ + R/2 ≤ R := by
    change span x z + R/2 ≤ R
    linarith
  have he := h.around hl
  have hu := (h.direction hf hR i j).around hl
  rw [recover] at he hu
  exact hd.exact hp hq (by positivity) (hf.shrink (half_le_self hR)) he hu
    (hp.within.dir_le _ _) (hq.within.dir_le _ _)

theorem DirectionDecay.relax (h : DirectionDecay F r η C) (hc : C ≤ D) (hd : 0 ≤ D)
    (hθ : θ ≤ η) : DirectionDecay F r θ D := by
  intro N M _ _ x y p v q u R hp hq hR hf he hu hv hw
  exact (h hp hq hR hf he hu hv hw).trans
    (mul_le_mul hc (exp_rate hR hθ) (exp_pos _).le hd)

theorem Local.sum_left (h : Local F) (hg : RegularSites F) (i : Fin 2) (j : Fin 3) :
    Local (sumD i j F) := by
  constructor
  · intro r hr n
    obtain ⟨C,_,hh⟩ := h.columns hg hr n
    let A := 2^n * C * (2^n*1*max 2 1)
    refine ⟨max 1 A,le_max_left ..,?_⟩
    intro N _ p hp x
    exact (column_to_left (i := ((x,i),j)) hp.within (hh N p hp (x,i))).mono (le_max_right ..)
  intro r hr
  obtain ⟨η,A,hη,ha,hf⟩ := h.left_far hr
  obtain ⟨θ,B,hθ,_,hd⟩ := h.direction hr
  let β := min η θ
  let D := max A B
  have hβ : 0 < β := lt_min hη hθ
  have hd₀ : 0 ≤ D := (zero_le_one.trans ha).trans (le_max_left ..)
  have he : DirectionDecay F r β D := hd.relax (le_max_right ..) hd₀ (min_le_right ..)
  refine ⟨β/4,max 1 (3*(D * growth (β/2))),by positivity,le_max_left ..,?_⟩
  intro N M _ _ x y p q R hp hq hR hm hh
  rw [hg.sumD_eq hp.safe,hg.sumD_eq hq.safe]
  refine (compare_sites (x := x) (y := y) (R := R) hβ hd₀
    (fun z => ?_) (fun w => ?_) (hm.shrink (half_le_self hR))
    (fun _ hz => hh.inner_derivative hp hq hR hm he hz i j)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)
  · exact (hf N p hp x z i j).trans (mul_le_mul (le_max_left ..)
      (exp_rate (span_nonneg ..) (min_le_left ..)) (exp_pos _).le hd₀)
  exact (hf M q hq y w i j).trans (mul_le_mul (le_max_left ..)
    (exp_rate (span_nonneg ..) (min_le_left ..)) (exp_pos _).le hd₀)

end KS.Microscopic.Path
