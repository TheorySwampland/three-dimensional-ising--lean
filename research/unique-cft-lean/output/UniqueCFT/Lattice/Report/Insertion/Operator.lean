module

public import UniqueCFT.Lattice.Report.Insertion.Linearity
public import UniqueCFT.Lattice.Report.Insertion.Transfer
public import UniqueCFT.Lattice.Report.Vector.Map

/-! Both parts of the compact derivative, evaluated on any point of
the closed domain. All estimates here follow from the physical
finite steps and hold for every sufficiently large block ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Filter Response.Block
open Projection (bracket)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}

structure Transfer (D : Step P n w a) (u : Space P.menu.A) : Prop where
  ratio : w.value^2 * Projection.ratio < 1
  compact : IsCompactOperator (D.derivativeLimit u)
  smooth : ∃ M, D.SmoothReverse u M
  fixed : ∀ {r C : ℝ} (f : (Site → P.menu.A) → ℝ),
    Projection.Decay r C f → w.value^2*r < 1 → D.fixedPart u (bracket w a f) =
      ∑ k : Index n, bracket w a (D.reverse u (f ∘ Projection.shift k.val))
  change : ∀ v : Space P.menu.A, D.correction u v =
    bracket w a (fun x => D.reverse u (D.response x u v 0) x)
  decay : ∀ v : Space P.menu.A, ∃ C,
    Projection.Decay (w.value⁻¹^3) C (fun x => D.reverse u (D.response x u v 0) x)

theorem eventually_transfer (w : Weight) (hw : w.value^8*(3/4)<1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a)
      {u : Space P.menu.A}, u ∈ D.inputs → D.Transfer u := by
  have hw' := cube_rate w hw
  filter_upwards [eventually_ge_atTop 32,eventually_smooth_reverse w hw',
    fixedPart_bracket w hw,eventually_correction w hw',response_inputs_decay w hw']
    with n hn ht hf hc hd ν p P a D u hu
  obtain ⟨_,_,ht'⟩ := ht
  obtain ⟨_,_,hd'⟩ := hd D
  obtain ⟨B⟩ := D.block_map
  have hb : u ∈ B.domain := by rwa [← D.inputs_eq_domain B]
  exact ⟨Projection.ratio_weight w hw,D.derivative_compact B hn hw hb,⟨_,ht' D hu⟩,
    hf D B hb,hc D hu,fun v => ⟨_,hd' hu v⟩⟩

variable {D : Step P n w a} {u : Space P.menu.A} (ht : D.Transfer u)
    {C : ℝ} {f : (Site → P.menu.A) → ℝ} (hf : Projection.Decay Projection.ratio C f)

include ht hf

theorem Transfer.fine :
    (∃ B, Projection.Decay (w.value⁻¹^3) B
      (∑ k : Index n, D.reverse u (f ∘ Projection.shift k.val))) ∧
    D.fixedPart u (bracket w a f) =
      bracket w a (∑ k : Index n, D.reverse u (f ∘ Projection.shift k.val)) := by
  obtain ⟨_,hs⟩ := ht.smooth
  have he := Projection.bracket_sum a (pow_pos (inv_pos.mpr w.pos) 3)
    (pow_lt_one₀ (inv_nonneg.mpr w.pos.le) w.decay (by decide : (3:ℕ) ≠ 0))
    w.cube_decay (fun k : Index n => D.reverse u (f ∘ Projection.shift k.val))
    (fun k => ⟨_,hs ((hf.boxBound ht.ratio).translated k.val)⟩) Finset.univ
  exact ⟨he.1,(ht.fixed f hf ht.ratio).trans he.2.symm⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem Transfer.full :
    D.derivativeLimit u (bracket w a f) =
      bracket w a ((∑ k : Index n, D.reverse u (f ∘ Projection.shift k.val)) +
        fun x => D.reverse u (D.response x u (bracket w a f) 0) x) := by
  obtain ⟨⟨_,hs⟩,he⟩ := ht.fine hf
  obtain ⟨_,hc⟩ := ht.decay (bracket w a f)
  rw [hs.bracket_add hc w.cube_decay,← he,← ht.change,fixedPart,sub_apply,sub_add_cancel]

end UniqueCFT.Report.Radial.Step
end
