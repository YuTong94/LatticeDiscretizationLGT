import KSRefinement.EnergyOverlap

/-!
# The open regular event and the closed inner-tile test

The event is defined on lifts and detects a full plaquette in the
inner cube, with both bounding faces included. Its pullback through k
steps only uses links of the corresponding closed fine cube.
-/

noncomputable section
namespace KS.Tile
open Cover Axial Binary Grid MeasureTheory
open Wilson (SU2)

def cube (c : Site) (a b : ℤ) := {x : Site | ∀ i, c i+a ≤ x i ∧ x i ≤ c i+b}

def innerCube (c : Site) := cube c 2 6

def Square (D : Set Site) (x : Site) (i j : Fin 3) :=
  x ∈ D ∧ step x i ∈ D ∧ step x j ∈ D ∧ step (step x i) j ∈ D

def bad (d : ℝ) (c : Site) : Set Links :=
  {U | ∃ x i j, Square (innerCube c) x i j ∧ d ≤ cost (face U x i j)}

def good (d : ℝ) : Set Links := {U | ∀ x i j, cost (face U x i j) < d}

theorem margin_inside (k : ℕ) (c : Site) :
    margin k (innerCube c) ⊆ cube ((2^k:ℕ) • c) 0 (8*(2^k:ℕ)) := by
  rintro y ⟨x,hx,hy⟩ i
  have hh := (coord_le _ i).trans hy
  have hp : (0:ℤ) < (2^k:ℕ) := by positivity
  have h₀ := mul_le_mul_of_nonneg_left (hx i).1 hp.le
  have h₁ := mul_le_mul_of_nonneg_left (hx i).2 hp.le
  simp only [Pi.sub_apply,Pi.smul_apply] at hh ⊢
  simp only [nsmul_eq_mul] at hh ⊢
  have hl : (x i:ℤ)*(2^k:ℕ) - (2^k:ℕ) ≤ y i := by rw [mul_comm]; omega
  have hu : y i ≤ (2^k:ℕ)*x i + (2^k:ℕ) := by omega
  constructor <;> linarith only [hp,h₀,h₁,hl,hu]

theorem bad_local {U V : Links} (d : ℝ) (k : ℕ) (c : Site)
    (h : Agree (cube ((2^k:ℕ) • c) 0 (8*(2^k:ℕ))) U V) :
    raw^[k] U ∈ bad d c ↔ raw^[k] V ∈ bad d c := by
  have hh := Agree.iterate k (h.mono (margin_inside k c))
  have he {x : Site} {i j : Fin 3} (hs : Square (innerCube c) x i j) :=
    hh.face hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  constructor
  · rintro ⟨x,i,j,hs,hx⟩
    exact ⟨x,i,j,hs,by rwa [← he hs]⟩
  rintro ⟨x,i,j,hs,hx⟩
  exact ⟨x,i,j,hs,by rwa [he hs]⟩

theorem cost_continuous : Continuous cost :=
  continuous_const.sub (Quaternion.continuous_re.comp continuous_subtypeVal)

theorem face_continuous (x : Site) (i j : Fin 3) : Continuous (fun U => face U x i j) := by
  unfold face
  have h (e : Edge) : Continuous (fun U : Links => U e) := continuous_apply e
  exact (((h (x,i)).fun_mul (h (step x i,j))).fun_mul
    (h (step x j,i)).fun_inv).fun_mul (h (x,j)).fun_inv

theorem measurable_bad (d : ℝ) (c : Site) : MeasurableSet (bad d c) := by
  unfold bad
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun j => ?_
  by_cases h : Square (innerCube c) x i j
  · simp only [h,true_and]
    exact measurableSet_le measurable_const (cost_continuous.comp (face_continuous x i j)).measurable
  simp [h]

theorem measurable_good (d : ℝ) : MeasurableSet (good d) := by
  unfold good
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_lt (cost_continuous.comp (face_continuous x i j)).measurable measurable_const

theorem bad_disjoint (d : ℝ) (c : Site) : Disjoint (bad d c) (good d) := by
  apply Set.disjoint_left.mpr
  rintro U ⟨x,i,j,_,h⟩ hg
  exact (not_lt.mpr h) (hg x i j)

theorem good_gauge (d : ℝ) (g : Frame) (U : Links) :
    Axial.gauge g U ∈ good d ↔ U ∈ good d := by
  simp only [good,Set.mem_ofPred_eq,face_gauge,cost_conj]

theorem bad_gauge (d : ℝ) (c : Site) (g : Frame) (U : Links) :
    Axial.gauge g U ∈ bad d c ↔ U ∈ bad d c := by
  simp only [bad,Set.mem_ofPred_eq,face_gauge,cost_conj]

theorem cube_add {x c : Site} {a b : ℤ} (hx : x ∈ cube c a b) (v : Site) :
    v+x ∈ cube (v+c) a b := by
  intro i
  simp only [Pi.add_apply]
  constructor <;> linarith only [(hx i).1,(hx i).2]

theorem Square.add {x c : Site} {a b : ℤ} {i j : Fin 3}
    (h : Square (cube c a b) x i j) (v : Site) :
    Square (cube (v+c) a b) (v+x) i j := by
  simp only [Square,← shift_step]
  exact ⟨cube_add h.1 v,cube_add h.2.1 v,cube_add h.2.2.1 v,cube_add h.2.2.2 v⟩

theorem translate_bad {d : ℝ} {c : Site} {U : Links} (v : Site) (h : translate v U ∈ bad d c) :
    U ∈ bad d (v+c) := by
  obtain ⟨x,i,j,hs,he⟩ := h
  exact ⟨v+x,i,j,hs.add v,by rwa [← translate_face]⟩

theorem bad_periodic {N T : ℕ} {d : ℝ} {c v : Site} {U : Links} (h : Repeats N T U)
    (hc : project N T c = project N T v) (he : U ∈ bad d c) : U ∈ bad d v := by
  have hh : translate (v-c) U ∈ bad d c := by
    rw [h.translate (by rw [project_sub,hc,sub_self])]
    exact he
  simpa only [sub_add_cancel] using translate_bad _ hh

end KS.Tile
