import KSRefinement.RepeatEnergy

/-!
# Translation invariance and descent of tree-fixed variations
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Grid Finset
open scoped Classical

variable {N T k L : ℕ} [NeZero N] [NeZero T] [NeZero L]

theorem array_injective : Function.Injective (array (N := N) (T := T) (k := k)) := by
  intro x y h
  have hh := congrArg (squeeze (N*2^k) (T*2^k) (2^k)) h
  simp only [array,squeeze_inflate] at hh
  exact funext fun i => congrFun (congrFun hh i.1) i.2

def slide (N T k : ℕ) [NeZero N] [NeZero T] (v : Site) : (Source N T k → ℝ) →L[ℝ] (Source N T k → ℝ) :=
  LinearMap.toContinuousLinearMap
    (⟨⟨fun x i => array x ((2^k:ℕ) • v + site i.1.val.1,i.1.val.2) i.2,by
      intro x y
      funext i
      simp only [Pi.add_apply,array_add]⟩,by
      intro t x
      funext i
      simp only [Pi.smul_apply,array_smul,RingHom.id_apply]⟩ :
        (Source N T k → ℝ) →ₗ[ℝ] (Source N T k → ℝ))

theorem array_slide (v : Site) (x : Source N T k → ℝ) :
    array (slide N T k v x) = moveBy ((2^k:ℕ) • v) (array x) := by
  have hu : PeriodicCoords (N*2^k) (T*2^k) (moveBy ((2^k:ℕ) • v) (array x)) := by
    intro a b h i
    exact inflate_period (N := N*2^k) (T := T*2^k) (s := 2^k) (fun e j => x (e,j))
      ((2^k:ℕ) • v + a) ((2^k:ℕ) • v + b) (by rw [project_add,h,project_add]) i
  have hz : TreeZero (2^k) (moveBy ((2^k:ℕ) • v) (array x)) := by
    rintro ⟨a,i⟩ h
    exact inflate_tree (by positivity : 0 < (2:ℕ)^k) (dvd_mul_left ..) (dvd_mul_left ..)
      (fun e j => x (e,j)) ((2^k:ℕ) • v + a,i) (by
        simpa only [Cube.Tree,crosses,offset_add] using h)
  exact inflate_squeeze hu hz

theorem slide_add (u v : Site) (x : Source N T k → ℝ) :
    slide N T k u (slide N T k v x) = slide N T k (v+u) x := by
  apply array_injective
  rw [array_slide,array_slide,array_slide]
  funext ⟨a,i⟩
  simp only [moveBy,shift_apply,smul_add,add_assoc]

theorem slide_eq {v u : Site} (h : project N T v = project N T u) (x : Source N T k → ℝ) :
    slide N T k v x = slide N T k u x := by
  have hs := project_smul (show project N T (v-u) = 0 by rw [project_sub,h,sub_self]) (2^k)
  rw [smul_sub,project_sub,sub_eq_zero] at hs
  apply array_injective
  rw [array_slide,array_slide]
  funext ⟨a,i⟩
  exact inflate_period (N := N*2^k) (T := T*2^k) (s := 2^k) (fun e j => x (e,j))
      ((2^k:ℕ) • v + a) ((2^k:ℕ) • u + a) (by rw [project_add,hs,project_add]) i

theorem slide_repeat {v : Site} (hv : project N T v = 0) (x : Source N T k → ℝ) :
    slide (N*L) (T*L) k v (repeatFine N T k L x) = repeatFine N T k L x := by
  apply array_injective
  rw [array_slide,array_repeat]
  funext ⟨a,i⟩
  exact inflate_period (N := N*2^k) (T := T*2^k) (s := 2^k) (fun e j => x (e,j))
      ((2^k:ℕ) • v + a) a (by rw [project_add,project_smul hv,zero_add]) i

theorem slide_descend (x : Source (N*L) (T*L) k → ℝ)
    (h : ∀ v, project N T v = 0 → slide (N*L) (T*L) k v x = x) :
    ∃ y, repeatFine N T k L y = x := by
  have hp : PeriodicCoords (N*2^k) (T*2^k) (array x) := by
    intro a b he i
    obtain ⟨ha,ho⟩ := Cube.split (by positivity : 0 < (2:ℕ)^k) he
    let v := cell (2^k) a - cell (2^k) b
    have hx : (2^k:ℕ) • v + b = a := by
      unfold v
      rw [smul_sub,← Cube.origin,← Cube.origin,sub_add_eq_add_sub,
        add_sub_assoc,Cube.residue,← ho,Cube.origin_add]
    have hh := congrArg array (h v (by unfold v; rw [project_sub,ha,sub_self]))
    rw [array_slide] at hh
    simpa only [moveBy,shift_apply,hx] using congrFun hh (b,i)
  have hz : TreeZero (2^k) (array x) :=
    inflate_tree (by positivity) (dvd_mul_left ..) (dvd_mul_left ..) _
  refine ⟨fun e => array x (site e.1.val.1,e.1.val.2) e.2,array_injective ?_⟩
  rw [array_repeat]
  exact inflate_squeeze hp hz

/-- Translation invariance allows testing a linear functional on repeated inputs only. -/
theorem invariant_vanish (D : (Source (N*L) (T*L) k → ℝ) →L[ℝ] ℝ)
    (hs : ∀ v, project N T v = 0 → ∀ x, D (slide (N*L) (T*L) k v x) = D x)
    (hr : ∀ y, D (repeatFine N T k L y) = 0) : D = 0 := by
  let P := Point (N*L) (T*L)
  let π := project (N*L) (T*L)
  let K : Finset P := univ.filter fun a => project N T (site a) = 0
  have hK : K.Nonempty := by
    refine ⟨π 0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have he := project_down (dvd_mul_right N L) (dvd_mul_right T L)
      (project_site (π 0))
    exact he.trans (by simp [project])
  ext x
  let V : P → Source (N*L) (T*L) k → ℝ := fun a => slide (N*L) (T*L) k (site a) x
  have ht (v : Site) (hv : project N T v = 0) :
      slide (N*L) (T*L) k v (∑ a ∈ K, V a) = ∑ a ∈ K, V a := by
    rw [map_sum]
    unfold K
    rw [sum_filter,sum_filter]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (π v))
      (fun a => if project N T (site a) = 0 then V a else 0))
    refine sum_congr rfl fun a _ => ?_
    have he : π (site (a + π v)) = π (site a + v) := by
      simp only [π,project_site,project_add]
    have hl := project_down (dvd_mul_right N L) (dvd_mul_right T L) he
    rw [project_add,hv,add_zero] at hl
    change _ = if project N T (site (a + π v)) = 0 then V (a + π v) else 0
    rw [hl]
    split
    · exact (slide_add v (site a) x).trans (slide_eq he.symm x)
    rfl
  obtain ⟨y,hy⟩ := slide_descend _ ht
  have he := hr y
  rw [hy,map_sum,sum_congr (s₂ := K) rfl
    (fun a ha => hs (site a) (mem_filter.mp ha).2 x),sum_const,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (card_pos.mpr hK).ne')

end KS.Flat
