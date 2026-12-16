module

public import UniqueCFT.Lattice.Report.Projection.Mean
public import UniqueCFT.Lattice.Report.Radial.Limit
public import UniqueCFT.Lattice.Report.Speed.Update

/-! The continuum cylinder masses determine a unique radial state.
The statement uses the uniform tail estimate only on actual lattice
instruments. No regularity of the limiting kernel is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D Radial
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t : ℕ → ℕ} {W : ∀ k, Allowed P (s k)} {V : ∀ k, Allowed P (t k)}
    {μ : FieldLaw} {K : Kernel P.menu.A} {w : Weight} {a : P.menu.A}
    {u v : Space P.menu.A}

def cylinderRatio {A : Type} [Fintype A] (μ : FieldLaw) (K : Kernel A) (j : ℕ)
    (a : A) (x : Site → A) :=
  Real.log (Projection.mass μ K (surround j) (Function.update x 0 (x 0))) -
    Real.log (Projection.mass μ K (surround j) (Function.update x 0 a))

structure Encodes (P : Protocol ν p) (μ : FieldLaw) (K : Kernel P.menu.A)
    (w : Weight) (a : P.menu.A) (u : Space P.menu.A) : Prop where
  mem : u ∈ P.states w a
  bound : ∀ j x, dist (cylinderRatio μ K j a x) (read w x u) ≤ 2*(P.tail j/(P.menu.floor/2))

theorem Encodes.read_limit (h : Encodes P μ K w a u) (x : Site → P.menu.A) :
    Tendsto (fun j => cylinderRatio μ K j a x) atTop (𝓝 (read w x u)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun j => h.bound j x)
  simpa only [zero_div,mul_zero] using (P.tendsto_tail.div_const (P.menu.floor/2)).const_mul 2

theorem Encodes.unique (h : Encodes P μ K w a u) (k : Encodes P μ K w a v) : u = v :=
  state_ext h.mem k.mem fun x _ => tendsto_nhds_unique (h.read_limit x) (k.read_limit x)

def encoded (P : Protocol ν p) (μ : FieldLaw) (K : Kernel P.menu.A)
    (w : Weight) (a : P.menu.A) : Space P.menu.A :=
  if h : ∃ u, Encodes P μ K w a u then h.choose else 0

theorem Encodes.eq (h : Encodes P μ K w a u) : u = encoded P μ K w a := by
  have he : ∃ u, Encodes P μ K w a u := ⟨u,h⟩
  rw [encoded,dite_eq_left he]
  exact h.unique he.choose_spec

namespace Mixed

variable (h : Mixed s W μ K)

include h

theorem reindex {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Mixed (s ∘ k) (fun j => W (k j)) μ K :=
  fun S x F => (h S x F).comp hk

theorem mass_limit (S : Finset Site) (x : Site → P.menu.A) :
    Tendsto (fun j => ∫ σ, Instrument.likelihood (W j).copies S x σ ∂ν.val.toMeasure)
      atTop (𝓝 (Projection.mass μ K S x)) := by
  simpa only [FunLike.coe_one,Pi.one_apply,one_mul] using! h S x (1 : TemperedField →ᵇ ℝ)

theorem mass_lower (S : Finset Site) (x : Site → P.menu.A) :
    (P.menu.floor/2)^S.card ≤ Projection.mass μ K S x :=
  ge_of_tendsto (h.mass_limit S x) (.of_forall fun k => (W k).record_lower S x)

theorem log_limit (S : Finset Site) (x : Site → P.menu.A) :
    Tendsto (fun j => (W j).logRecord S x) atTop (𝓝 (Real.log (Projection.mass μ K S x))) :=
  (h.mass_limit S x).log ((pow_pos (half_pos P.menu.pos) _).trans_le (h.mass_lower S x)).ne'

theorem ratio_limit (j : ℕ) (a : P.menu.A) (x : Site → P.menu.A) :
    Tendsto (fun k => (W k).finiteQ j a x) atTop (𝓝 (cylinderRatio μ K j a x)) :=
  (h.log_limit _ _).sub (h.log_limit _ _)

theorem encodes (hu : Tendsto (fun k => (W k).radial w a) atTop (𝓝 u)) :
    Encodes P μ K w a u := by
  refine ⟨(show IsClosed (P.states w a) from isClosed_closure).mem_of_tendsto hu
    (.of_forall fun k => (W k).mem_states w a),fun j x => ?_⟩
  apply le_of_tendsto ((h.ratio_limit j a x).dist (((read w x).continuous.tendsto u).comp hu))
  filter_upwards with k
  simpa only [Function.comp_apply,Allowed.read_radial] using (W k).finiteQ_error j a x

theorem radial_unique (h' : Mixed t V μ K) (w : Weight) (a : P.menu.A)
    (hu : Tendsto (fun k => (W k).radial w a) atTop (𝓝 u))
    (hv : Tendsto (fun k => (V k).radial w a) atTop (𝓝 v)) :
    u = v :=
  (h.encodes hu).unique (h'.encodes hv)

set_option synthInstance.maxHeartbeats 100000 in
theorem tendsto_radial (w : Weight) (a : P.menu.A) :
    Tendsto (fun k => (W k).radial w a) atTop (𝓝 (encoded P μ K w a)) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨z,_,k,hk,hz⟩ := (P.states_compact w a).tendsto_subseq
    (fun i => (W (j i)).mem_states w a)
  have he := ((h.reindex (hj.comp hk.tendsto_atTop)).encodes (u := z) (w := w) (a := a) hz).eq
  exact ⟨k,he ▸ hz⟩

theorem encoded_spec (w : Weight) (a : P.menu.A) :
    Encodes P μ K w a (encoded P μ K w a) :=
  h.encodes (h.tendsto_radial w a)

theorem encoded_mem (w : Weight) (a : P.menu.A) : encoded P μ K w a ∈ P.states w a :=
  (h.encoded_spec w a).mem

theorem q_limit (w : Weight) (a : P.menu.A) (x : Site → P.menu.A) :
    Tendsto (fun k => (W k).q a x) atTop (𝓝 (read w x (encoded P μ K w a))) := by
  simpa only [Function.comp_def,Allowed.read_radial] using
    ((read w x).continuous.tendsto _).comp (h.tendsto_radial w a)

end Mixed

theorem Realized.encoded_spec (h : Realized P μ K) (w : Weight) (a : P.menu.A) :
    Encodes P μ K w a (encoded P μ K w a) := by
  obtain ⟨_,_,_,_,hm⟩ := h
  exact hm.encoded_spec w a

end UniqueCFT.Report.Lift
end
