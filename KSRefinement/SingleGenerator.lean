import KSRefinement.SingleKernel

/-!
# The one-bond generator and its polynomial domain
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Single
open Wilson Energy MeasureTheory Function

def distinguished : Link 1 := (0,0)

def shift (j : Fin 3) (t : ℝ) (u : SU2) := (⟨circle j t,circle_unit j t⟩ : SU2) * u

def d (j : Fin 3) (f : SU2 → ℂ) (u : SU2) :=
  deriv (fun t => f (shift j t u)) 0

def component (G : ℝ) (f : SU2 → ℂ) (u : SU2) :=
  ((G/2:ℝ):ℂ) * (-∑ j : Fin 3, d j (d j f) u)

theorem turn_pick (j : Fin 3) (t : ℝ) (U : Config 1) :
    pick (turn distinguished j t U) = shift j t (pick U) := by
  simp [pick,turn,distinguished,shift]

theorem pick_D (f : SU2 → ℂ) (j : Fin 3) :
    D distinguished j (f ∘ pick) = d j f ∘ pick := by
  funext U
  simp only [D,comp_apply,turn_pick,d]

theorem pick_D_other (f : SU2 → ℂ) {e : Link 1} (h : e ≠ distinguished) (j : Fin 3) :
    D e j (f ∘ pick) = 0 := by
  have he : (0,0) ≠ e := Ne.symm h
  funext U
  simp only [D,comp_apply,pick,turn,ite_eq_right he]
  simp

theorem component_eq (G : ℝ) (f : SU2 → ℂ) :
    electric G (f ∘ pick) = component G f ∘ pick := by
  funext U
  rw [electric_apply,Finset.sum_eq_single_of_mem distinguished (Finset.mem_univ _)]
  · simp only [casimir,pick_D,comp_apply,component,Complex.real_smul]
  intro e _ he
  have hz (j : Fin 3) : D e j 0 = 0 := D_const 0 _ _
  simp [casimir,pick_D_other _ he,hz]

def Good (f : C(SU2,ℂ)) := ∃ n, (f ∘ pick) ∈ space 1 n

theorem good_one : Good 1 := ⟨0,one_mem 0⟩

theorem Good.mul {f g : C(SU2,ℂ)} (hf : Good f) (hg : Good g) : Good (f*g) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨n+m,mul_mem hn hm⟩

variable {f : C(SU2,ℂ)}

theorem Good.continuous (hf : Good f) (G : ℝ) : Continuous (component G f) := by
  obtain ⟨n,hn⟩ := hf
  have h := cont (electric_mem hn G)
  rw [component_eq] at h
  have hh := h.comp (both_cont.comp (continuous_id.prodMk (continuous_const (y := 1))))
  simpa only [comp_def,uncurry,id_eq,pick_both] using hh

def Good.generator (hf : Good f) (G : ℝ) : C(SU2,ℂ) :=
  ⟨component G f,hf.continuous G⟩

theorem Good.graph (hf : Good f) (G : ℝ) :
    Graph G 0 (unitWave f) (unitWave (hf.generator G)) := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨domain hn,(electric_graph hn G).eq.trans (component_eq _ _)⟩

end KS.Hamiltonian.Poly.Single
