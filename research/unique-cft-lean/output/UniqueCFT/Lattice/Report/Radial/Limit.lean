module

public import UniqueCFT.Lattice.Report.Radial.Read
public import UniqueCFT.Lattice.Report.LogState

/-! Compactness and faithfulness of the radial coordinates. Even
pointwise measurements on finite changes of the anchor distinguish
all states in the compact closure, including nonphysical limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Radial
open scoped Topology ENNReal Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
  {w : Weight} {a : P.menu.A} {u v : Space P.menu.A}

def Protocol.states (P : Protocol ν p) (w : Weight) (a : P.menu.A) : Set (Space P.menu.A) :=
  closure {z | ∃ (m : ℕ) (W : Allowed P m), W.radial w a = z}

theorem Allowed.mem_states (W : Allowed P s) (w : Weight) (a : P.menu.A) :
    W.radial w a ∈ P.states w a :=
  subset_closure ⟨s,W,rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem Protocol.states_compact (P : Protocol ν p) (w : Weight) (a : P.menu.A) :
    IsCompact (P.states w a) := by
  apply (P.region_compact w).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (P.region_compact w).isClosed
  rintro _ ⟨_,W,rfl⟩
  exact W.radial_mem w a

namespace Radial

variable {A : Type}

def anchored (a : A) (x : Site → A) : Prop :=
  ∃ S : Finset Site, ∀ j, j ∉ S → x j = a

theorem anchored_pin (a : A) (n : ℕ) (y : Table A n) : anchored a (pin a n y) :=
  ⟨around 0 n,fun j hj => by simp [pin,Instrument.overwrite,hj]⟩

theorem anchored_cut (a : A) (n : ℕ) (x : Site → A) : anchored a (cut a n x) :=
  anchored_pin a n _

variable [Fintype A]

theorem layer_continuous (a : A) (w : Weight) (n : ℕ) (y : Table A n) :
    Continuous (fun f : Space A => layer a (fun x => read w x f) n y) := by
  cases n with
  | zero => exact (read w _).continuous
  | succ n => exact (read w _).continuous.sub (read w _).continuous

theorem layer_read (hu : u ∈ P.states w a) (n : ℕ) (y : Table P.menu.A n) :
    u n y = w.value^n * layer a (fun x => read w x u) n y := by
  have hc : Continuous (fun f : Space P.menu.A => f n y) :=
    (continuous_apply y).comp (lp.lipschitzWith_one_eval ∞ n).continuous
  refine closure_minimal ?_
    (isClosed_eq hc (continuous_const.mul (layer_continuous a w n y))) hu
  rintro _ ⟨_,W,rfl⟩
  simp only [Set.mem_ofPred_eq, Pi.mul_apply,Allowed.read_radial,Allowed.radial_apply]

theorem state_ext (hu : u ∈ P.states w a) (hv : v ∈ P.states w a)
    (h : ∀ x, anchored a x → read w x u = read w x v) : u = v := by
  apply lp.ext
  funext n y
  rw [layer_read hu,layer_read hv]
  cases n with
  | zero => rw [layer,layer,h _ (anchored_pin _ _ _)]
  | succ n => rw [layer,layer,h _ (anchored_pin _ _ _),h _ (anchored_cut _ _ _)]

set_option synthInstance.maxHeartbeats 100000 in
theorem limit_of_read {f : ℕ → Space P.menu.A} (hf : ∀ k, f k ∈ P.states w a)
    (h : ∀ x, anchored a x → ∃ c, Tendsto (fun k => read w x (f k)) atTop (𝓝 c)) :
    ∃ z ∈ P.states w a, Tendsto f atTop (𝓝 z) := by
  obtain ⟨z,hz,k,hk,hk'⟩ := (P.states_compact w a).tendsto_subseq hf
  refine ⟨z,hz,tendsto_of_subseq_tendsto ?_⟩
  intro j hj
  obtain ⟨z',hz',l,hl,hl'⟩ := (P.states_compact w a).tendsto_subseq (fun i => hf (j i))
  have he : z = z' := by
    apply state_ext hz hz'
    intro x hx
    obtain ⟨c,hc⟩ := h x hx
    have h₁ := (read w x).continuous.tendsto z
    have h₂ := (read w x).continuous.tendsto z'
    exact (tendsto_nhds_unique (h₁.comp hk') (hc.comp hk.tendsto_atTop)).trans
      (tendsto_nhds_unique (hc.comp (hj.comp hl.tendsto_atTop)) (h₂.comp hl'))
  exact ⟨l,he.symm ▸ hl'⟩

end Radial

theorem Allowed.radial_limit {s : ℕ → ℕ} (W : ∀ k, Allowed P (s k)) (w : Weight) (a : P.menu.A)
    (h : ∀ x, anchored a x → ∃ c, Tendsto (fun k => (W k).q a x) atTop (𝓝 c)) :
    ∃ z ∈ P.states w a, Tendsto (fun k => (W k).radial w a) atTop (𝓝 z) := by
  apply limit_of_read (fun k => (W k).mem_states w a)
  simpa only [read_radial] using h

theorem Orbit.radial_iff (O : Orbit P s n) (w : Weight) (a : P.menu.A) :
    (∃ z ∈ P.states w a, Tendsto (fun k => (O.state k).radial w a) atTop (𝓝 z)) ↔
      O.Converges := by
  rw [← O.rootLimit_iff a]
  refine ⟨?_,Allowed.radial_limit O.state w a⟩
  rintro ⟨z,_,hz⟩ x _
  refine ⟨read w x z,?_⟩
  simpa only [Function.comp_def,Allowed.read_radial] using ((read w x).continuous.tendsto z).comp hz

end UniqueCFT.Report
end
