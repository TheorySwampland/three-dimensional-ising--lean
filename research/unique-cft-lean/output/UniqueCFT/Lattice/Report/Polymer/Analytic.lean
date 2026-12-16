module

public import UniqueCFT.Lattice.Report.Polymer.Real
public import UniqueCFT.Analysis.Normal.Analytic

/-! An analytic map of a finite output table is analytic with values
in the polymer space. The same assertion for an infinite table follows
at any smaller weight under a uniform bound on the stronger norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Space

open QFTModel.Ising3D Set Filter
open scoped Classical Topology

variable {A : Type} {r s C : ℝ} [Fact (1 < r)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}

def pack (r : ℝ) [Fact (1 < r)] (f : (Site → A) → ℂ) : Space A r :=
  if h : ∃ C, Controlled r f C then h.choose_spec.lift else 0

theorem read_pack {f : (Site → A) → ℂ} (h : Controlled r f C) (x : Site → A) :
    read r x (pack r f) = f x := by
  rw [pack,dite_eq_left (show ∃ C, Controlled r f C from ⟨C,h⟩),Controlled.read_lift]

def entry (r : ℝ) [Fact (1 < r)] (S : Finset Site) (y : ↥S → A) : Space A r :=
  pack r (fun x => if S.restrict x = y then 1 else 0)

theorem read_entry (S : Finset Site) (y : ↥S → A) (x : Site → A) :
    read r x (entry r S y) = if S.restrict x = y then 1 else 0 := by
  obtain ⟨k,hk⟩ := Cover.finite 0 S
  unfold entry
  refine read_pack (Controlled.atom hk ?_ zero_le_one ?_) x
  · intro z t he
    rw [show S.restrict z = S.restrict t from funext fun i => he i i.property]
  intro z
  split <;> simp

variable [Fintype A]

def display (r : ℝ) [Fact (1 < r)] (a : A) (S : Finset Site) (f : (Site → A) → ℂ) : Space A r :=
  ∑ y : ↥S → A, f (Instrument.overwrite S (fun _ => a) y) • entry r S y

@[simp] theorem read_display (a : A) (S : Finset Site) (f : (Site → A) → ℂ) (x : Site → A) :
    read r x (display r a S f) = f (Instrument.overwrite S (fun _ => a) (S.restrict x)) := by
  simp [display,map_sum,read_entry,smul_eq_mul]

theorem display_analytic (r : ℝ) [Fact (1 < r)] (a : A) (S : Finset Site)
    {f : E → (Site → A) → ℂ} (hf : ∀ x, AnalyticOnNhd ℂ (fun u => f u x) V) :
    AnalyticOnNhd ℂ (fun u => display r a S (f u)) V := by
  intro u hu
  exact Finset.analyticAt_fun_sum _ fun y _ =>
    (hf (Instrument.overwrite S (fun _ => a) y) u hu).smul analyticAt_const

theorem analytic_finite (a : A) (S : Finset Site) {Q : E → Space A r}
    (ho : IsOpen V) (hf : ∀ x, AnalyticOnNhd ℂ (fun u => read r x (Q u)) V)
    (hs : ∀ u ∈ V, ∀ x y, (∀ i ∈ S, x i = y i) → read r x (Q u) = read r y (Q u)) :
    AnalyticOnNhd ℂ Q V := by
  intro u hu
  refine (display_analytic r a S (f := fun v x => read r x (Q v)) hf u hu).congr ?_
  filter_upwards [ho.mem_nhds hu] with v hv
  apply ext
  intro x
  rw [read_display]
  exact hs v hv _ _ fun i hi => by simp [Instrument.overwrite,hi,Finset.restrict]

end UniqueCFT.Report.Polymer.Space
end
