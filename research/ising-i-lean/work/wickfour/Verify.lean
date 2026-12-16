import IsingI.WickFour

open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

example (μ : FieldLaw) (E : OS 2 E2.InteriorPositiveTime E4.Schwartz)
    (hr : IsSchwingerFamilyOf μ E) (R : WightmanFamily 2) (hw : IsWickPair E.S R.W)
    (h₄ : HasNegativeFourthCumulants μ) : HasNonzeroTruncatedFourPoint R.W :=
  IsingI.wick_four_nonzero μ E hr h₄ R hw

#print axioms IsingI.WickFour.cumulant_wick_integral
#print axioms IsingI.WickFour.differentiableOn_truncated
#print axioms IsingI.WickFour.tendsto_truncated
#print axioms IsingI.wick_four_nonzero
