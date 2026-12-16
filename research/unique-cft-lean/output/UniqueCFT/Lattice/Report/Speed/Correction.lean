module

public import UniqueCFT.Lattice.Report.Speed.Initial
public import UniqueCFT.Lattice.Report.Speed.Calibrate
public import UniqueCFT.Lattice.Report.Restart.Letter
import Mathlib.Tactic.Linarith

/-! Give the physical correction a single globally analytic formula.
The normalized reference factors only enter the estimates. The
number of iterations can be fixed after the size of the box is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Protocol.Certified

open QFTModel.Ising3D Rigidity Radial Set Restart
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {d n : ℕ}

theorem calibration (H : P.Certified d n) (w : Weight) (a b : P.menu.A)
    (F : ∀ s, Set (Allowed P s)) (A : Space P.menu.A → ℝ → ℝ)
    {c C r q ε L : ℝ} (hc : 0 < c) (hC : c ≤ C) (hr : r ∈ Ioc (0:ℝ) (1/2))
    (hε : 0 < ε)
    (hA : ∀ g : Space P.menu.A → ℝ, (∀ u, AnalyticAt ℝ g u) →
      ∀ u, AnalyticAt ℝ (fun v => A v (g v)) u)
    (hstart : ∀ s, ∀ W ∈ F s, |W.automatic d n b / W.referenceGain n - 1| ≤ r)
    (hcenter : ∀ s, ∀ W ∈ F s, |A (W.radial w a) (W.referenceGain n) - q| ≤ c*r)
    (hslope : ∀ s, ∀ W ∈ F s, ∀ x ∈ Icc (1-r) (1+r), ∀ y ∈ Icc (1-r) (1+r), x ≤ y →
      c*(y-x) ≤ A (W.radial w a) (y*W.referenceGain n) - A (W.radial w a) (x*W.referenceGain n) ∧
      A (W.radial w a) (y*W.referenceGain n) - A (W.radial w a) (x*W.referenceGain n) ≤ C*(y-x))
    (hchange : ∀ s, ∀ W ∈ F s, ∀ V ∈ F s, ∀ D > (0:ℝ), Close W V D → LetterClose W V D →
      (∀ i x b, |(W.conditional i x).mass b - (V.conditional i x).mass b| ≤ L*D) ∧
      ∀ θ ∈ Icc (1-r) (1+r),
        |A (W.radial w a) (θ*W.referenceGain n) - A (V.radial w a) (θ*V.referenceGain n)| ≤ ε*D) :
    ∃ G : Space P.menu.A → ℝ, (∀ u, AnalyticAt ℝ G u) ∧
      (∀ s, ∀ W ∈ F s, |G (W.radial w a) / W.referenceGain n - 1| ≤ r) ∧
      ∀ s, ∀ W ∈ F s, ∀ V ∈ F s, ∀ D > (0:ℝ), Close W V D → LetterClose W V D →
        |G (W.radial w a) / W.referenceGain n - G (V.radial w a) / V.referenceGain n| ≤
          (1+4/c)*ε*D := by
  obtain ⟨K,hK,h₀⟩ := H.initial_ratio b L
  obtain ⟨k,hk⟩ := Calibrate.exists_iterations hc hC hr hε hK
  let G := fun u => Calibrate.iterate C q (Radial.gain P d n w b u) (A u) k
  let m := fun s (W : Allowed P s) => W.automatic d n b / W.referenceGain n
  let f := fun s (W : Allowed P s) θ => A (W.radial w a) (θ*W.referenceGain n)
  have he (s) (W : Allowed P s) : G (W.radial w a) / W.referenceGain n =
      Calibrate.iterate C q (m s W) (f s W) k := by
    unfold G
    rw [W.gain_radial,Calibrate.iterate_div _ _ _ _ _ (H.ready.positive s W).ne']
  have hv (s) (W : Allowed P s) (hw : W ∈ F s) : Calibrate.Valid c C r q (m s W) (f s W) := by
    refine ⟨?_,?_,hslope s W hw⟩
    · have hx := abs_le.mp (hstart s W hw)
      unfold m
      constructor <;> linarith only [hx.1,hx.2]
    simpa only [f,one_mul] using hcenter s W hw
  have hb (s) (W : Allowed P s) (hw : W ∈ F s) : |m s W| ≤ 2 := by
    have hh := (hv s W hw).bounds hr
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hh.1)]
    exact hh.2
  refine ⟨G,analytic_iterate H w b A C q k hA,?_,?_⟩
  · intro s W hw
    rw [he,abs_le]
    have hs := (hv s W hw).stable hc hC hr k
    constructor <;> linarith only [hs.1,hs.2]
  intro s W hw V hv' D hd h hl
  rw [he,he]
  obtain ⟨hc',hf⟩ := hchange s W hw V hv' D hd h hl
  exact hk (hv s W hw) (hv s V hv') hd.le (h₀ W V hd (hb s W hw) (hb s V hv') h hc') hf

end UniqueCFT.Report.Protocol.Certified
end
