module

public import UniqueCFT.Model.Report.Synchronous
public import UniqueCFT.Model.Report.Calibrated
public import UniqueCFT.Model.Report.RealKernel
public import UniqueCFT.Model.Report.Separate
public import UniqueCFT.Lattice.Report.Lift.Invariant
public import UniqueCFT.Model.Report.Even

/-! Identification of the state selected by the actual chart with
the continuum kernel selected by microscopic contraction. In particular
the tangent used for the linear transfer and that used for the
endpoint estimate are the same fixed point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Selection Lift
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {V G : Set LawProfile} {x : LawProfile} {μ : FieldLaw} {Δ r : ℝ}
    {g : Gain P} {i : P.menu.I} {K : Kernel P.menu.A} {u : Space P.menu.A}

set_option synthInstance.maxHeartbeats 100000

theorem Chart.width (C : Chart P n w a i g V) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 (lawProfile μ))) :
    Width ν p μ (fun l => scale C.s n (j l)) := by
  have hp (l) := (C.orbit.state (j l)).pos
  have ht : Tendsto (fun l : ℕ => n^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt C.ratio
  have hl : Tendsto (fun l => scale C.s n (j l)) atTop atTop :=
    tendsto_atTop_mono (fun l => by
      rw [scale_eq]
      exact Nat.le_mul_of_pos_left _ C.orbit.start_pos) (ht.comp hj)
  refine ⟨hp,hl,⟨⟨fun l => inv_pos.mpr (Nat.cast_pos.mpr (hp l)),?_⟩,C.width_law hj hy⟩⟩
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hl)

theorem Chart.fixed_code (C : Chart P n w a D.slot g V)
    (he : C.activeGain = D.parameter)
    (hs : Sound D μ Δ (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V))
    (hk : Eligible P D.slot μ K) (hf : step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hu : u ∈ C.fiber (lawProfile μ)) (hfix : C.block.step u = u) :
    u = encoded P μ K w a := by
  obtain ⟨j,hj,hy,hu⟩ := hu
  have h := C.width hj hy
  obtain ⟨t,ht,W,_,hW,_,_⟩ := h.paired ((hs.stable h).mono fun _ v => v.1) hk hk
  have hsyn : Synchronous P w a μ u (encoded P μ K w a) 2 :=
    ⟨_,fun l => C.orbit.state (j (t l)),W,h.comp ht.tendsto_atTop,hu.comp ht.tendsto_atTop,
      hW.mixed.tendsto_radial w a,fun _ => Restart.strong_two _ _⟩
  exact hsyn.fixed_equal hs (C.asBlock he) hfix (hs.encoded_fixed hk hf (C.asBlock he)).2

structure Physical (D : Step P n w a) (C : Chart P n w a D.slot g V) (x : LawProfile) where
  μ : FieldLaw
  Δ : ℝ
  K : Kernel P.menu.A
  profile : x = lawProfile μ
  active : C.activeGain = D.parameter
  sound : Sound D μ Δ (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V)
  eligible : Eligible P D.slot μ K
  fixed : Fixed P D.slot μ n D.positive Δ K
  stationary : step D μ Δ K =ᵐ[μ.toMeasure] K
  fiber : C.fiber x = {encoded P μ K w a}

namespace Physical

variable {C : Chart P n w a D.slot g V} (R : Physical D C x)

def code := encoded P R.μ R.K w a

theorem mem : R.code ∈ C.block.domain :=
  (R.sound.encoded_fixed R.eligible R.stationary (C.asBlock R.active)).1

theorem fixed_code : C.block.step R.code = R.code :=
  (R.sound.encoded_fixed R.eligible R.stationary (C.asBlock R.active)).2

theorem differential (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1) :
    IsCompactOperator (D.evenDerivative R.code) ∧
    HasFDerivAtFilter C.block.step (D.evenDerivative R.code)
      (𝓝[C.block.domain] R.code ×ˢ 𝓝[C.block.domain] R.code) :=
  D.chart_even R.active hn hw R.mem

end Physical

theorem physical_neighborhood (hs : StableOn (magneticOrbit ν p) G)
    (hc : G ⊆ clusterSet (magneticOrbit ν p)) (hx : x ∈ G) (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ ∃ (i : P.menu.I) (V : Set LawProfile),
      IsOpen V ∧ x ∈ V ∧
      ∀ᶠ n : ℕ in atTop, ∀ (w : Weight) (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ ∀ y ∈ G ∩ V, Nonempty (Physical D C y) := by
  obtain ⟨P,hM,i,V,ho,hx',hi,hn⟩ := calibrated_neighborhood hs hc hx hr hp
  refine ⟨P,hM,i,V,ho,hx',?_⟩
  filter_upwards [hn,eventually_interior P,P.eventually_fit] with n hn hI hF w a
  obtain ⟨D,C,rfl,he,hcon,hmargin,h⟩ := hn w a
  refine ⟨D,C,rfl,?_⟩
  intro y hy
  obtain ⟨u,_,hu,hfix⟩ := h y hy
  obtain ⟨b,μ,hμ,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hc hy.1)
  obtain ⟨Δ,hΔ⟩ := (fixed_iff_scale_covariant hμ).mp (fixed_of_stable hs ⟨b,hμ⟩ hy.1)
  have hS := Sound.of_slot (D := D) hμ hΔ (hI _) (hF _) (ho.mem_nhds hy.2) hi hmargin hcon
  obtain ⟨K,hk,hk',hf⟩ := hS.exists_fixed
  have heq := C.fixed_code he hS hk hf (hu.symm ▸ Set.mem_singleton u) hfix
  exact ⟨⟨μ,Δ,K,rfl,he,hS,hk,hk',hf,hu.trans (congrArg Singleton.singleton heq)⟩⟩

end UniqueCFT.Report.Radial
end
