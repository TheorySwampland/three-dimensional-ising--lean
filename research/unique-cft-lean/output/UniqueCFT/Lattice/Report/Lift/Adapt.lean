module

public import UniqueCFT.Lattice.Report.Lift.Sound
import UniqueCFT.Lattice.Report.Reweight

/-! On the same spin configuration one changes the magnetic
normalization and the letter gain simultaneously. Continuous
incoming rows allow both changes to pass through the mean error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Response.Block Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {μ : FieldLaw} {K : Kernel P.menu.A}
    {W : ∀ j, Allowed P (s j)} {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Δ : ℝ} {F : Sensor P.menu.A} {i : P.menu.I}

def adapt (P : Protocol ν p) (i : P.menu.I) (K : Kernel P.menu.A) (n : ℕ)
    (hn : 0 < n) (X : TemperedField) (v : ℝ × ℝ) :=
  (product K n (enlarge n hn v.1 X)).bind ((P.menu.rule i).block n v.2 P.menu.mark)

theorem adapt_continuous (P : Protocol ν p) (i : P.menu.I) (F : Sensor P.menu.A)
    (n : ℕ) (hn : 0 < n) (b : P.menu.A) :
    Continuous (fun z : TemperedField × ℝ × ℝ => (adapt P i F.read n hn z.1 z.2).mass b) := by
  let T := fun z : TemperedField × ℝ × ℝ => enlarge n hn z.2.1 z.1
  have ht : Continuous T :=
    (enlarge_continuous n hn).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul
  · exact continuous_finsetProd _ fun j _ =>
      (F.continuous (x j)).comp ((Coupling.shift (latticePoint 1 j.val)).continuous.comp ht)
  have hh : Continuous (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) :=
    continuous_iff_continuousAt.mpr fun t => (block_differentiable (i := i) n t b x).continuousAt
  exact hh.comp (continuous_snd.comp continuous_snd)

theorem after_continuous (P : Protocol ν p) (i : P.menu.I) (F : Sensor P.menu.A)
    (n : ℕ) (hn : 0 < n) (Δ α : ℝ) (b : P.menu.A) :
    Continuous (fun X => (after P i F.read n hn Δ α X).mass b) :=
  by
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul _ continuous_const
    exact continuous_finsetProd _ fun j _ => (F.continuous (x j)).comp
      ((Coupling.shift (latticePoint 1 j.val)).continuous.comp (fine_continuous n hn Δ))

theorem after_floor (P : Protocol ν p) (i : P.menu.I) (K : Kernel P.menu.A)
    (n : ℕ) (hn : 0 < n) (Δ α : ℝ) :
    Floor (after P i K n hn Δ α) P.menu.floor :=
  fun _ b => Law.bind_lower _ _ ((P.menu.rule i).block_lower n α P.menu.mark) b

set_option maxHeartbeats 850000 in
theorem Parity.after (h : Parity K P.menu.flip) (i : P.menu.I)
    (n : ℕ) (hn : 0 < n) (Δ α : ℝ) :
    Parity (Lift.after P i K n hn Δ α) P.menu.flip := by
  intro X b
  let φ := P.menu.flip
  let e : Equiv.Perm (Table n P.menu.A) := Function.Involutive.toPerm (fun x => φ ∘ x)
    (fun x => funext fun j => P.menu.involutive (x j))
  have hf : fine n hn Δ (-X) = -fine n hn Δ X := by
    ext f
    simp only [fine,smul_apply,ContinuousLinearMap.comp_apply,neg_apply,smul_eq_mul,mul_neg]
  have he (x : Table n P.menu.A) : (product K n (fine n hn Δ (-X))).mass (φ ∘ x) =
      (product K n (fine n hn Δ X)).mass x := by
    rw [hf]
    apply Finset.prod_congr rfl
    intro j _
    simp only [map_neg,Function.comp_apply,φ,h _ _]
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  exact congrArg₂ (· * ·) (he x).symm
    ((P.menu.rule i).block_flip n α P.menu.mark P.menu.odd x b).symm

theorem Width.error_limit (hs : Width ν p μ s) (hΔ : IsScaleCovariant μ Δ)
    (hm : ∀ j, Matches (W j) F.read) (hw : Mixed s W μ F.read) (D : Step P n w a) :
    Tendsto (fun j => (W j).error n D.slot (D.parameter (s j) (W j))) atTop
      (𝓝 (∫ X, (step D μ Δ F.read X).distance (D.rule.sensor.read X) ∂μ.toMeasure)) := by
  let J := fun X v => (adapt P D.slot F.read n D.positive X v).distance (D.rule.sensor.read X)
  have hj : Continuous (Function.uncurry J) :=
    continuous_finsetSum _ fun b _ => ((adapt_continuous P D.slot F n D.positive b).sub
      ((D.rule.sensor.continuous b).comp continuous_fst)).abs
  have hu := tendsto_integral_joint (hs.next hΔ D.positive).field
    ((hs.change_limit hΔ D.positive).prodMk_nhds (hw.setting_limit D)) hj
    (fun _ _ => distance_bound _ _)
  apply hu.congr'
  filter_upwards [hs.enlarge_lattice hΔ D.positive] with j he
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  simp only [J,adapt]
  rw [Law.distance_symm]
  rw [show enlarge n D.positive (change ν p n (s j))
    (normalizedMagnetization ν p ((s j*n:ℕ):ℝ)⁻¹ σ) =
    normalizedMagnetization ν p (s j:ℝ)⁻¹ σ from he σ, ← (hm j).product]
  rfl

end UniqueCFT.Report.Lift
end
