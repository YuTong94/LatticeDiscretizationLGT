import KSRefinement.PlaneAction

/-!
# Gauge covariance from tests on plane waves

Test a coarse gradient against the circulation of each output face.
Extraction of a single Fourier coefficient gives the point-source gauge
test. The coordinate tree recovers the potential at every fine site.
-/

noncomputable section
namespace KS.Cover
open Brillouin Strip Real Finset
open Fiber (Dir Momentum Vector Q)

def probe (θ : Momentum) (v : Vector) (b : Edge) :=
  character (center θ) b.1 * v b.2

def testGrad (θ : Momentum) := probe θ (Fiber.coarse θ 1)

def WaveGauge (T : Edge → Edge → ℝ) :=
  ∀ θ : Momentum, ∃ A : Edge → ℂ,
    (∀ a, HasSum (fun b => (T a b:ℂ) * testGrad θ b) (A a)) ∧
    ∀ x i j, A (x,i) + A (step x i,j) - A (step x j,i) - A (x,j) = 0

variable {T : Edge → Edge → ℝ}

theorem char_step (θ : Momentum) (x : Site) (j : Dir) :
    character (center θ) (step x j) = character (center θ) x * Tent.phase (θ j) := by
  rw [step,character_add]
  congr 1
  simp [character,Pi.single_apply,apply_ite (fun a : ℤ => _ ^ a),center,Tent.phase]

theorem testGrad_eq (θ : Momentum) (b : Edge) :
    testGrad θ b = character (center θ) (step b.1 b.2) - character (center θ) b.1 := by
  rw [testGrad,probe,Fiber.coarse_apply,Q,mul_one,char_step,mul_sub_one]

theorem testGrad_norm (θ : Momentum) (b : Edge) : ‖testGrad θ b‖ ≤ 2 := by
  rw [testGrad_eq]
  exact (norm_sub_le _ _).trans_eq (by rw [character_norm,character_norm,one_add_one_eq_two])

theorem testGrad_continuous (b : Edge) : Continuous (fun θ => testGrad θ b) := by
  simp only [testGrad_eq]
  exact (char_continuous _).sub (char_continuous _)

theorem spike_coeff (x y : Site) :
    avg (fun θ => character (center θ) (-x) * character (center θ) y) = (spike x y:ℂ) := by
  simp only [← character_add,avg_char,spike,neg_add_eq_zero]
  by_cases h : y = x
  · simp [h]
  simp [h,Ne.symm h]

theorem grad_coeff (x : Site) (b : Edge) :
    avg (fun θ => character (center θ) (-x) * testGrad θ b) = (grad (spike x) b:ℂ) := by
  simp only [testGrad_eq,mul_sub]
  rw [avg_sub ((char_continuous _).mul (char_continuous _))
    ((char_continuous _).mul (char_continuous _)),spike_coeff,spike_coeff,
    grad,Complex.ofReal_sub]

theorem gradient_test {w : Field} {A : Momentum → ℂ} (hw : Summable w)
    (h : ∀ θ, HasSum (fun b => (w b:ℂ)*testGrad θ b) (A θ)) (x : Site) :
    HasSum (fun b => ((w b * grad (spike x) b:ℝ):ℂ))
      (avg fun θ => character (center θ) (-x) * A θ) := by
  let f := fun (b : Edge) (θ : Momentum) => (w b:ℂ) * (character (center θ) (-x) * testGrad θ b)
  have hf (b) : Continuous (f b) :=
    continuous_const.mul ((char_continuous _).mul (testGrad_continuous _))
  have hb (b θ) : ‖f b θ‖ ≤ ‖w b‖ * 2 := by
    unfold f
    rw [norm_mul,Complex.norm_real,norm_mul,character_norm,one_mul]
    exact mul_le_mul_of_nonneg_left (testGrad_norm _ _) (norm_nonneg _)
  have hs (θ) : HasSum (fun b => f b θ) (character (center θ) (-x) * A θ) :=
    ((h θ).mul_left _).congr_fun (fun b => mul_left_comm _ _ _)
  simpa only [f,avg_const_mul,grad_coeff,Complex.ofReal_mul] using
    avg_hasSum (hw.norm.mul_right 2) hf hb hs

theorem WaveGauge.closed (hw : WaveGauge T) (hs : ∀ a, Summable (T a)) (f : Face) :
    ClosedRow (circulation T f) := by
  rcases f with ⟨x,i,j⟩
  have hc : Summable (circulation T (x,i,j)) :=
    (((hs (x,i)).add (hs (step x i,j))).sub (hs (step x j,i))).sub (hs (x,j))
  have ht (θ) : HasSum (fun b => (circulation T (x,i,j) b:ℂ) * testGrad θ b) 0 := by
    obtain ⟨A,hA,hz⟩ := hw θ
    have hh := (((hA (x,i)).add (hA (step x i,j))).sub (hA (step x j,i))).sub (hA (x,j))
    rw [hz x i j] at hh
    simpa only [circulation,curl,Complex.ofReal_sub,Complex.ofReal_add,sub_mul,add_mul] using hh
  intro y
  apply Complex.hasSum_ofReal.mp
  simpa [avg,mean] using gradient_test (A := fun _ => 0) hc ht y

theorem potential {A : Field} (h : ∀ f, curl A f = 0) : grad (path A) = A := by
  have ht : tree A = 0 := by
    funext e
    rcases e with ⟨x,i⟩
    rw [← point_eta x]
    fin_cases i <;> simp [tree0,tree1,tree2,h,line]
  exact (sub_eq_zero.mp ht).symm

theorem WaveGauge.gauge (hw : WaveGauge T) (hs : ∀ a, Summable (T a)) : GaugeRows T := by
  intro y
  let A : Field := fun a => ∑' b, T a b * grad (spike y) b
  have hh (a) : HasSum (fun b => T a b * grad (spike y) b) (A a) := by
    apply Summable.hasSum
    refine Summable.of_norm_bounded _ ((hs a).norm.mul_right 2) ?_
    intro b
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold grad spike
    split_ifs <;> norm_num
  have hz : ∀ f, curl A f = 0 := by
    rintro ⟨x,i,j⟩
    have ht := (((hh (x,i)).add (hh (step x i,j))).sub (hh (step x j,i))).sub (hh (x,j))
    apply ht.unique
    simpa only [circulation,curl,add_mul,sub_mul] using hw.closed hs (x,i,j) y
  exact ⟨path A,by rw [potential hz]; exact hh⟩

end KS.Cover
