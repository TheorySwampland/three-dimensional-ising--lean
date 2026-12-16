module

public import UniqueCFT.Lattice.Report.Radial.Initial

/-! The initial rooted state at a limit of magnetic fields is
well-defined. Only a finite probability formula and the geometric
modulus are used, even when translated cells are conditioned. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter QFTModel.Ising3D
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {μ : FieldLaw}
    {u v : Space P.menu.A} {m : ℕ → ℕ} {q : ℕ → Space P.menu.A}

/-- Formula on a fixed finite observation table, meaningful at
every field law. -/
def logSlice (P : Protocol ν p) (i : P.menu.I) (a : P.menu.A) (k : ℕ)
    (x : Site → P.menu.A) (μ : FieldLaw) : ℝ :=
  record P i μ (surround k) (Function.update x 0 (x 0)) -
    record P i μ (surround k) (Function.update x 0 a)

theorem continuous_logSlice (P : Protocol ν p) (i : P.menu.I) (a : P.menu.A) (k : ℕ)
    (x : Site → P.menu.A) : Continuous (logSlice P i a k x) :=
  (continuous_record _ _ _ _).sub (continuous_record _ _ _ _)

theorem logSlice_bound {s : ℕ} (hi : P.applicable s i) (w : Weight) (a : P.menu.A)
    (k : ℕ) (x : Site → P.menu.A) :
    dist (logSlice P i a k x (normalizedFieldLaw ν p (s:ℝ)⁻¹))
      (read w x ((Allowed.initial hi).radial w a)) ≤ 2 * (P.tail k / (P.menu.floor / 2)) := by
  rw [Allowed.read_radial,logSlice,← initial_record hi,← initial_record hi]
  exact (Allowed.initial hi).finiteQ_error k a x

def Reset (P : Protocol ν p) (i : P.menu.I) (w : Weight) (a : P.menu.A)
    (μ : FieldLaw) (u : Space P.menu.A) : Prop :=
  u ∈ P.states w a ∧ ∀ k x,
    dist (logSlice P i a k x μ) (read w x u) ≤ 2 * (P.tail k / (P.menu.floor / 2))

theorem Reset.unique (h : Reset P i w a μ u) (h' : Reset P i w a μ v) : u = v := by
  apply state_ext h.1 h'.1
  intro x _
  apply dist_le_zero.mp
  have ht := (P.tendsto_tail.div_const (P.menu.floor / 2)).const_mul 2
  rw [zero_div,mul_zero] at ht
  apply ge_of_tendsto (show Tendsto (fun k => 2 * (P.tail k / (P.menu.floor / 2)) +
    2 * (P.tail k / (P.menu.floor / 2))) atTop (𝓝 0) by simpa only [add_zero] using ht.add ht)
  exact .of_forall fun k => (dist_triangle_left _ _ (logSlice P i a k x μ)).trans
    (add_le_add (h.2 k x) (h'.2 k x))

set_option synthInstance.maxHeartbeats 100000 in
theorem reset_of_tendsto (hμ : Tendsto (fun j => normalizedFieldLaw ν p (m j : ℝ)⁻¹)
    atTop (𝓝 μ)) (ht : Tendsto q atTop (𝓝 u))
    (hq : ∀ᶠ j in atTop, ∃ h : P.applicable (m j) i, q j = (Allowed.initial h).radial w a) :
    Reset P i w a μ u := by
  constructor
  · refine (P.states_compact w a).isClosed.mem_of_tendsto ht ?_
    filter_upwards [hq] with j hj
    obtain ⟨h,he⟩ := hj
    rw [he]
    exact Allowed.mem_states _ w a
  intro k x
  apply le_of_tendsto ((((continuous_logSlice _ _ _ _ _).tendsto μ).comp hμ).dist
    (((read w x).continuous.tendsto u).comp ht))
  filter_upwards [hq] with j hj
  obtain ⟨h,he⟩ := hj
  simpa only [Function.comp_apply,he] using logSlice_bound h w a k x

set_option synthInstance.maxHeartbeats 100000 in
theorem reset_subseq (hμ : Tendsto (fun j => normalizedFieldLaw ν p (m j : ℝ)⁻¹)
    atTop (𝓝 μ))
    (hq : ∀ᶠ j in atTop, ∃ h : P.applicable (m j) i, q j = (Allowed.initial h).radial w a) :
    ∃ (k : ℕ → ℕ) (z : Space P.menu.A), Tendsto k atTop atTop ∧
      Reset P i w a μ z ∧ Tendsto (q ∘ k) atTop (𝓝 z) := by
  have hm : ∀ᶠ j in atTop, q j ∈ P.states w a := by
    filter_upwards [hq] with j hj
    obtain ⟨h,he⟩ := hj
    rw [he]
    exact Allowed.mem_states _ w a
  obtain ⟨z,_,k,hk,hz⟩ := (P.states_compact w a).tendsto_subseq' hm.frequently
  exact ⟨k,z,hk.tendsto_atTop,reset_of_tendsto (m := m ∘ k)
    (hμ.comp hk.tendsto_atTop) hz (hk.tendsto_atTop.eventually hq),hz⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem Reset.tendsto (h : Reset P i w a μ u)
    (hμ : Tendsto (fun j => normalizedFieldLaw ν p (m j : ℝ)⁻¹) atTop (𝓝 μ))
    (hq : ∀ᶠ j in atTop, ∃ h : P.applicable (m j) i, q j = (Allowed.initial h).radial w a) :
    Tendsto q atTop (𝓝 u) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨k,z,_,hz,hk⟩ := reset_subseq (m := m ∘ j) (q := q ∘ j)
    (hμ.comp hj) (hj.eventually hq)
  exact ⟨k,(hz.unique h) ▸ hk⟩

end UniqueCFT.Report.Radial
end
