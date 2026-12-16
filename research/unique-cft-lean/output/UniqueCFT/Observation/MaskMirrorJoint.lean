module

public import UniqueCFT.Observation.MaskMirrorReadout

/-! Both parities of the corrected increment on the joint observation.
Only the actual grid masks are tested. The reflection acts on the same
pair of global Gaussian samples used by all local boxes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

/-- Simultaneous negation of the two global noise samples. -/
def negateNoisePair (W : Type*) [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] :
    (W × W) ≃ᵐ (W × W) :=
  MeasurableEquiv.prodCongr (Homeomorph.neg W).toMeasurableEquiv
    (Homeomorph.neg W).toMeasurableEquiv

theorem measurePreserving_negateNoisePair :
    MeasurePreserving (negateNoisePair W) ((stdGaussian W).prod (stdGaussian W))
      ((stdGaussian W).prod (stdGaussian W)) := by
  have h : MeasurePreserving (fun x : W => -x) (stdGaussian W) (stdGaussian W) :=
    ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  exact h.prod h

namespace Tiling.MaskedContrast

variable {I T : Type*} [Fintype I] {N M K R : ℕ} {s : Scale} {Δ : ℝ}
    {a : Fin 3} {b : Space} {p : ↥(grid N K)}
    {V : Submodule ℝ (WindowSignal N M p)} [FiniteDimensional ℝ V]
    {σ : I → Index → ℝ} {τ : T → Index → ℝ}
    {A : T → V} {P Q : I → V} {w : I → ℝ}

/-- The signed likelihood is evaluated on the local readout of the
common observation, using the same two noises for every mask. -/
def ReadsChart (D : MaskedContrast N M K (T × W × W))
    (H : ∀ S, StableMask V ((gridMask N M K).region S))
    (U : V →ₗᵢ[ℝ] W) (A : T → V) (P Q : I → V) (w : I → ℝ) : Prop :=
  ∀ S x, D.corrected p ((gridMask N M K).region S) x =
    Mixture.logContrast w P Q
      ((H S).select (A x.1 + readProjection U x.2.1) (readProjection U x.2.2))

variable {D : MaskedContrast N M K (T × W × W)}
    {H : ∀ S, StableMask V ((gridMask N M K).region S)}
    {U : V →ₗᵢ[ℝ] W}

/-- Lift an even log contrast and a sign-reversing signal to a common
two-noise observation. -/
theorem ReadsChart.even (hD : D.ReadsChart H U A P Q w)
    (f : T → T) (hA : ∀ t, A (f t) = -A t)
    (he : ∀ y, Mixture.logContrast w P Q (-y) = Mixture.logContrast w P Q y)
    (x : T × W × W) :
    D.correctedIncrement p (f x.1, negateNoisePair W x.2) = D.correctedIncrement p x := by
  have hg (S : Finset ↥(grid N K)) :
      D.corrected p ((gridMask N M K).region S) (f x.1, negateNoisePair W x.2) =
        D.corrected p ((gridMask N M K).region S) x := by
    have hn (y z : V) : (H S).select (-y) (-z) = -(H S).select y z :=
      Subtype.ext (switchInput_neg (H S).measurable _ _)
    change D.corrected p _ (f x.1, -x.2.1, -x.2.2) = _
    rw [hD, hD]
    simp only [hA, map_neg, ← neg_add, hn, he]
  apply averageIncrement_congr
  intro S _
  simp only [cellIncrement, Pi.sub_apply, Function.comp_apply, hg]

/-- Lift an exchange of the signed likelihoods to the same global
noise pair. The projection to this local box intertwines the exchange. -/
theorem ReadsChart.odd (hD : D.ReadsChart H U A P Q w)
    (hn : 0 < N) (ho : p.val.2 ∈ ordinary N M p.val.1)
    (m : StableMirror V (reflect a (width N p.val.1) p.val.2))
    (f : T → T) (hA : ∀ t, A (f t) = m.action (A t))
    (hex : ∀ y, Mixture.logContrast w P Q (m.action y) = -Mixture.logContrast w P Q y)
    (x : T × W × W) :
    D.correctedIncrement p (f x.1, liftNoisePair U m.isometry x.2) =
      -D.correctedIncrement p x := by
  let g := gridMirror a p ho
  have hg (S : Finset ↥(grid N K)) :
      D.corrected p ((gridMask N M K).region (S.map g.toEmbedding))
        (f x.1, liftNoisePair U m.isometry x.2) =
      -D.corrected p ((gridMask N M K).region S) x := by
    rw [hD, hD]
    have hy : A (f x.1) + readProjection U (liftNoisePair U m.isometry x.2).1 =
        m.action (A x.1 + readProjection U x.2.1) := by
      rw [hA, map_add]
      exact congrArg _ (readProjection_liftReadout U m.isometry _)
    have hz : readProjection U (liftNoisePair U m.isometry x.2).2 =
        m.action (readProjection U x.2.2) := readProjection_liftReadout U m.isometry _
    dsimp only
    rw [hy, hz, m.action_select (H S) _ (gridMask_mirror_ae hn a p ho S)]
    exact hex _
  apply averageIncrement_reflect _ p g (gridMirror_self a p ho)
  intro S _
  have hin : insert p (S.map g.toEmbedding) = (insert p S).map g.toEmbedding := by
    rw [Finset.map_insert, Equiv.coe_toEmbedding, show g p = p from gridMirror_self a p ho]
  simp only [cellIncrement, Pi.sub_apply, Function.comp_apply, hin, hg, neg_sub_neg, neg_sub]

/-- Evenness under simultaneous sign reversal of the input spins and
both noises, pointwise on the full sample space. -/
theorem chart_even_joint (hD : D.ReadsChart H U A P Q w)
    (hA : RepresentsInput N M R p τ (fun t => (A t).val))
    (hP : RepresentsChart N M R p Δ b σ (fun i => (P i).val))
    (hQ : RepresentsChart N M R p Δ (-b) σ (fun i => (Q i).val))
    (e : Equiv.Perm I) (hw : ∀ i, w (e i) = w i) (he : ∀ i, σ (e i) = -σ i)
    (f : T → T) (hf : ∀ t, τ (f t) = -τ t) (x : T × W × W) :
    D.correctedIncrement p (f x.1, negateNoisePair W x.2) = D.correctedIncrement p x := by
  have hP' (i : I) : P (e i) = -P i := Subtype.ext (hP.flip e he i)
  have hQ' (i : I) : Q (e i) = -Q i := Subtype.ext (hQ.flip e he i)
  exact hD.even f (hA.flip f hf) (Mixture.logContrast_even e hw hP' hQ') x

/-- The common-noise involution is lifted from the finite local mirror.
Only the spin labels, their weights and the sampled signal representatives
enter the exchange of the two corrected likelihoods. -/
theorem chart_odd_joint (hD : D.ReadsChart H U A P Q w)
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hR : 0 < R) (hd : 4 * N ∣ R)
    (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (ho : p.val.2 ∈ ordinary N M p.val.1)
    (hA : RepresentsInput N M R p τ (fun t => (A t).val))
    (hP : RepresentsChart N M R p Δ b σ (fun i => (P i).val))
    (hQ : RepresentsChart N M R p Δ (-b) σ (fun i => (Q i).val))
    (m : StableMirror V (reflect a (width N p.val.1) p.val.2))
    (e : Equiv.Perm I) (hw : ∀ i, w (e i) = w i)
    (he : ∀ i j, σ (e i) (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) j) = σ i j)
    (f : T → T)
    (hf : ∀ t j, τ (f t) (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) j) = τ t j)
    (x : T × W × W) :
    D.correctedIncrement p (f x.1, liftNoisePair U m.isometry x.2) =
      -D.correctedIncrement p x := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  have hex := RepresentsChart.mirror hN hM hL hsmall hR hd hb ha hP hQ m e he
  exact hD.odd hn ho m f (hA.mirror hn hR hd m f hf)
    (Mixture.logContrast_exchange m.action e hw (fun i => (hex i).1) (fun i => (hex i).2)) x

end Tiling.MaskedContrast

end UniqueCFT.Observation
end
