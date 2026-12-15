import KSRefinement.SpatialKernel

/-!
# Moving a time derivative onto two signed differences
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}


theorem line_eq (a : Vertex N) :
    line a = -(increment a * increment (-a)) := by
  have e : move a * move (-a) = 1 := by rw [← move_add,add_neg_cancel,move_zero]
  unfold line increment
  rw [sub_mul,mul_sub,e,mul_one,one_mul]
  abel

theorem laplace_eq (N : ℕ) [NeZero N] :
    laplace N = -(diff (axis 0) * diff (-axis 0) + diff (axis 1) * diff (-axis 1)) := by
  rw [laplace,generator,line_eq,line_eq,← neg_add,smul_neg,smul_add]
  simp only [diff,smul_mul_assoc,mul_smul_comm,smul_smul,sq]

def evolve (l : List (Vertex N)) (u : ℝ) := word l * heat N u

def rate (l : List (Vertex N)) (u : ℝ) := laplace N * evolve l u

def second (i : Fin 2) (l : List (Vertex N)) := axis i :: -axis i :: l

omit [NeZero N] in
theorem Steps.second {l : List (Vertex N)} (hl : Steps l) (i : Fin 2) :
    Steps (second i l) := (hl.cons (step_neg i)).cons (step_axis i)

theorem rate_eq (l : List (Vertex N)) (u : ℝ) :
    rate l u = -(evolve (second 0 l) u + evolve (second 1 l) u) := by
  have h (F G : Op N) : -F * G = -(F*G) := neg_mul F G
  rw [rate,laplace_eq,h,add_mul]
  simp only [evolve,second,word,mul_assoc]

theorem evolve_deriv (l : List (Vertex N)) (u : ℝ) :
    HasDerivAt (evolve l) (rate l u) u := by
  have h : invariant (laplace N) := move_laplace
  have hh : Commute (laplace N) (heat N u) :=
    ((Commute.refl (laplace N)).smul_right u).exp_right ℝ
  have hd := (heat_deriv N u).const_mul (word l)
  rw [← mul_assoc,((h.word_comm l).mul_left hh.symm).eq] at hd
  exact hd

theorem evolve_cont (l : List (Vertex N)) : Continuous (evolve l) :=
  continuous_iff_continuousAt.mpr fun u => (evolve_deriv l u).continuousAt

theorem rate_cont (l : List (Vertex N)) : Continuous (rate l) :=
  continuous_const.mul (evolve_cont l)

theorem evolve_apply_deriv (l : List (Vertex N)) (u : ℝ) (f : Field N) :
    HasDerivAt (fun t => evolve l t f) (rate l u f) u := by
  simpa only [map_zero,add_zero] using (evolve_deriv l u).clm_apply (hasDerivAt_const u f)

theorem evolve_nil (u : ℝ) : evolve (N := N) [] u = heat N u := by rw [evolve,word,one_mul]

theorem evolve_cons (a : Vertex N) (l : List (Vertex N)) (u : ℝ) :
    evolve (a::l) u = diff a * evolve l u := by rw [evolve,word,mul_assoc,evolve]

theorem rate_cons (a : Vertex N) (l : List (Vertex N)) (u : ℝ) :
    rate (a::l) u = diff a * rate l u := by
  have h : invariant (laplace N) := move_laplace
  rw [rate,rate,evolve_cons,← mul_assoc,← (h.diff_comm a).eq,mul_assoc]

omit [NeZero N] in
theorem Steps.append {l d : List (Vertex N)} (hl : Steps l) (hd : Steps d) :
    Steps (l ++ d) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hd a)

theorem word_evolve (d l : List (Vertex N)) (u : ℝ) :
    word d * evolve l u = evolve (d++l) u := by
  induction d with
  | nil => rw [word,one_mul,List.nil_append]
  | cons a d ih => rw [word,mul_assoc,ih,List.cons_append,evolve_cons]

theorem word_rate (d l : List (Vertex N)) (u : ℝ) :
    word d * rate l u = rate (d++l) u := by
  induction d with
  | nil => rw [word,one_mul,List.nil_append]
  | cons a d ih => rw [word,mul_assoc,ih,List.cons_append,rate_cons]

end KS.SpatialHeat
