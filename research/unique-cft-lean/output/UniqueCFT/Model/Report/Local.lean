module

public import UniqueCFT.Model.Report.Dynamics
public import UniqueCFT.Lattice.Report.Vector.Map
public import UniqueCFT.Lattice.Report.Vector.Actual

/-! A local analytic block rule and its actual orbit. Outside the
neighborhood of the slot the run can continue with the reference
gain. The compact block map and all its derivatives still use the
same unmodified analytic gain throughout their domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D Selection Filter
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {V : Set LawProfile} {δ : ℝ}

/-- Re-express the gain index without changing the block map or its domain. -/
def Chart.asBlock (C : Chart P n w a i g V) {b : Gain P} (h : C.activeGain = b) :
    BlockMap P n w a i b where
  domain := C.block.domain
  step := C.block.step
  compact := C.block.compact
  source := C.block.source
  target := C.block.target
  uniform := C.block.uniform
  graph := by rw [← h]; exact C.block.graph

namespace Step

variable (D : Step P n w a)

def policy (V : Set LawProfile) : Gain P := fun s W =>
  if P.applicable (s*n) D.slot ∧ magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V then
    D.parameter s W
  else W.referenceGain n

theorem policy_eq (W : Allowed P s) (hi : P.applicable (s*n) D.slot)
    (hv : magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V) :
    D.policy V s W = D.parameter s W := ite_eq_left ⟨hi,hv⟩

theorem policy_close (h : P.Ready n δ)
    (hG : ∀ s, ∀ W : Allowed P s, P.applicable (s*n) D.slot →
      magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
      |D.parameter s W / W.referenceGain n - 1| ≤ δ) :
    ∀ s, ∀ W : Allowed P s, |D.policy V s W / W.referenceGain n - 1| ≤ δ := by
  intro s W
  unfold policy
  split
  · next he => exact hG s W he.1 he.2
  rw [div_self (h.positive s W).ne',sub_self,abs_zero]
  exact h.tolerance.le

theorem chart (h : P.Ready n δ) (hn : 1 < n)
    (hG : ∀ s, ∀ W : Allowed P s, P.applicable (s*n) D.slot →
      magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
      |D.parameter s W / W.referenceGain n - 1| ≤ δ)
    (hV : ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m D.slot) :
    ∃ C : Chart P n w a D.slot (D.policy V) V, C.activeGain = D.parameter := by
  obtain ⟨B⟩ := D.block_map
  obtain ⟨m,j,hj⟩ := P.late.exists
  obtain ⟨O,_,ho,hp⟩ := h.prioritize (Allowed.initial hj) (D.policy V) (D.policy_close h hG) D.slot
  exact ⟨⟨m,O,hn,ho,hp.uses hn hV,D.parameter,fun _ W => D.policy_eq W,B⟩,rfl⟩

theorem chart_derivative {C : Chart P n w a D.slot g V} (he : C.activeGain = D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1) {u : Space P.menu.A} (hu : u ∈ C.block.domain) :
    IsCompactOperator (D.derivativeLimit u) ∧
    HasFDerivAtFilter C.block.step (D.derivativeLimit u) (𝓝[C.block.domain] u ×ˢ 𝓝[C.block.domain] u) :=
  ⟨D.derivative_compact (C.asBlock he) hn hw hu,D.derivative_strict (C.asBlock he) hn hw hu⟩

end Step
end UniqueCFT.Report.Radial
end
