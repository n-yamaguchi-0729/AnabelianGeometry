/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TwoPrimeSetExactSequence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetCover
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TwoPrimeSetCenter
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.OuterCentralizerExtension
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetCoverPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetCoverPrimaryMap
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameOpenCoverPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.FiniteCoverBoundaryType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenCoverArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticPrimaryCoverToBase
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedOpenCoverArithmeticPrimary
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetBaseArithmeticPrimary
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.ArithmeticPrimaryKernelAction
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeTameCoverArithmeticPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MarkedOpenCoverGeometricAction
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MatchedCoverPrimaryGaloisAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.ArithmeticPrimaryGeometricModels
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.NativeCharacteristicPrimaryData
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedGeometricPrimaryWeight
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticNumerics
public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryGeometricKernel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedTameType
public import Nyll.AnabelianGeometry.FiniteField.PointSections.QuasiSections
public import Nyll.AnabelianGeometry.FiniteField.PointSections.InteriorSectionCriterion
public import Nyll.AnabelianGeometry.FiniteField.PointSections.OpenGeometricSectionReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedInteriorPointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.RationalPointSectionClass
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionClassTransport
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.NestedCoverGroups
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverPointGaloisAction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalConstantCoverPointInclusion
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalConstantCoverPointSections
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RepointedFieldPointScalarExtension
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AssembledGeometricPointCorrespondence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedGeometricAbel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedHyperbolicOpenPointStage
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeGeometricPointCorrespondence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedProperOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverArtinTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverPointFrobeniusTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverDivisorArtin
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianArtin
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianNativeTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryJacobian
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryJacobianTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorArtinConstantPullback
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverTransferInjective
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameDivisorArtin
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedProperFirstCoverPointExistence
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointSections
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointExistence
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRay
public import Nyll.AnabelianGeometry.FiniteField.RayClass.PositiveGenusRayPointSeparation
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeneralizedJacobianRayArtin
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameGeneralizedJacobianKernel
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameBoundaryJacobianAbel
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryOpen
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryJacobianAbel
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRayDegree
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverJacobian
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverJacobianTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricJacobian
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel
public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianFinitePointDescent
public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianPointTowerGluing
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointStageCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenPointTowerCoefficient
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverPointSectionFrobenius
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricSectionActions
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionFrobeniusEquivalence
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.MarkedSectionFrobeniusComparison
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionFrobeniusTransfer
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelImageRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HyperbolicEtaleMetabelian
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.ThreeStepSmoothCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MixedAffineCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.AffineSchemeReconstruction
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRAbelianSpecialization
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationCriterion
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationKernelFormula
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRTameMixedSpecializationKernel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRResidueCharZeroSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRResidueCharZeroMixed
public import Nyll.AnabelianGeometry.WeightFiltration.OriginalProperMixedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.ProperMixedFiniteCriterion
public import Nyll.AnabelianGeometry.WeightFiltration.ProperMixedSpecializationAtClosed
public import Nyll.AnabelianGeometry.WeightFiltration.RelativeMixedPointedSurjective
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMixedSpecializationTransport
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.AuxiliaryJacobianMark
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianSpecializationCoinvariantTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianSpecializationKernelTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.CompletionResidueTameAbelian
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ArithmeticSpecializationChain
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ArithmeticSpecializationStep
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ArithmeticSpecializationCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianResidueAutomorphismLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianCompletedResidueLabels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianFixedCompletedCoefficientActions
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedMarkedResidueSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedMarkedGenericAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedMarkedPairActions
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedResidueCoefficientSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedClosedArithmeticSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedGenericMixedComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedOpenArithmeticLiftAtNativeSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedOpenBijectiveClosedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedOpenSpecializationLiftFamilyCharZero
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedClosedArithmeticSpecializationCharZero
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedMixedSpecializationPathTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMarkedSpecializationIntertwining
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueArithmeticCoefficientLabel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompleteDVRPrimaryInertia
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricAbelianCoefficientComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianCompletedCoefficientComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedStrictMarkedModelGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CanonicalClosedCurveChart
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedAbelianSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedCharZeroSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedAbelianSpecializationFibre
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperCompletedAbelianRelativeLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperRelativeTamePrimaryLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperClosedTopChart
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OpenProperSpecializationPath
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperCompleteSpecializationAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperFixedArithmeticLifts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperFixedCoefficientData
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperGenericMixedCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedPrimaryKernelAuxiliary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalAbelianSpecializationWiring
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalClosedGeometricTameComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedClosedTameComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedGenericCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedClosedTameKernel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalOpenMixedSpecializationTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMarkedOpenMixedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianOriginalMarkedOpenMixedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OrdinaryDVRMarkedOpenMixedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedMixedPointSourceTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedMarkedGenericProjection
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedMixedFromAbelianLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedMixedAndAbelianSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedMixedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OpenSpecializationAbelianSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OpenSpecializationFibreCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationPairedPointTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryKernelPairedCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedOpenProperSurjectivity
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedMixedGeometricSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianPrimeToSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricSpecializationModPower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimarySpecializationCoinvariantKernel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryCoinvariantComparisonKernel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeToInertiaTriviality
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.TamePrimaryTorsionFree
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.TamePrimaryTorsionFreeTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFiniteCriterionTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.SpecializationActualFirstStage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperAbelianSpecializationKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CompletionGeometricResidueFiber
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperEquicharacteristicZeroSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFiniteSpecialization
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkCompletionInertia
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkDVRCompletion
public import Nyll.EtaleFundamentalGroups.StrictHenselian.OrdinaryHenselizationDVR
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeOrdinaryGaloisRestriction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.GeometricInnerRestriction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricQuotientPreimage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticScalarPreimage
public import Nyll.ProCGroups.Abelian.PowerQuotientSpecialization
public import Nyll.ProCGroups.Abelian.SpecializationFirstStageResidual
public import Nyll.SchemeTheory.RingTheory.RegularLocal.PrimeChain
public import Nyll.SchemeTheory.RingTheory.RegularLocal.PrimeChainLocalization
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianCompatibleClosureActions
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianComparisonModulus
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AllGenusAbelianIsoUniqueness
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteUnramifiedSplitModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitelyGeneratedPrimeResidueModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitelyGeneratedPrimeValuation
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.MetabelianCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.MixedHyperbolicReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.NumberFieldOpenCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.MixedPuncturedCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.FinitelyGeneratedMixedPuncturedCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepAffineIsom
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepActionInjectivity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepSourceGrowth
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.CommonSplitMarkedModels
public import Nyll.AnabelianGeometry.CuspidalInertia.AbelianCoverNormalClosure
public import Nyll.AnabelianGeometry.CuspidalInertia.InvariantCuspCoefficients
public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicType
public import Nyll.AnabelianGeometry.WeightFiltration.OriginalMetabelianCuspidalCriterion
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspOuterCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspGaloisCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCoverCuspAction
public import Nyll.JacobianVarieties.Generalized.DivisorClassPoints
public import Nyll.JacobianVarieties.Generalized.ModulusFiniteExtensionLifts
public import Nyll.JacobianVarieties.Generalized.ModulusPicardFieldInjectivity
public import Nyll.JacobianVarieties.Generalized.ModulusPicardFieldLifting
public import Nyll.JacobianVarieties.Generalized.FiniteFieldDivisorClassPoints
public import Nyll.JacobianVarieties.Generalized.DivisorClassPointScalarPullback
public import Nyll.JacobianVarieties.Generalized.DivisorClassPointCurveIso
public import Nyll.JacobianVarieties.Generalized.ModulusAbelDifferenceBaseChange
public import Nyll.ClassFieldTheory.Algebra.Brauer.FiniteField
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.DiscriminantMinusTwenty
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.DiscriminantMinusTwentyComplexLattices
public import Nyll.AlgebraicCurves.Models.Sections.OncePuncturedCompactificationIso
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassSmoothCompactification
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassInfinityPlace
public import Nyll.AbelianVarieties.Tate.IsogenyPointMaps
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyEllipticEquations
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreeFunctionFields
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreeHorizontalDegrees
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreePointKernels
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreePointSurjectivity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreePointNaturality
public import Nyll.AnabelianGeometry.WeightFiltration.SinglePunctureIsogenyAbelianization
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.FullMetabelianCurveCenter
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.FullMetabelianAbelianAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.PeripheralArithmeticExtension
public import Nyll.EtaleFundamentalGroups.Inertia.MarkedRationalCuspMetabelianNormalizer
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverDegree
public import Nyll.ProCGroups.Abelian.CoprimeIndexAbelianEquivalence
public import Nyll.ProCGroups.FreeProC.ProfiniteNielsenShears
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyAffineNonisomorphism
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassCompactificationBoundaryMap
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.RankTwoPeripheralArithmeticExtension
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProfiniteAbelianCoordinates
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.SinglePuncturePeripheralMarking
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.SinglePunctureConstantModel
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.FullMetabelianPeripheralNaturality
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.GeometricAbelianPeripheralExtension
public import Nyll.EtaleFundamentalGroups.Inertia.AlignedRationalCuspMetabelianNormalizer
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyAbelianComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OneBoundaryAbelianCoverCharacters
public import Nyll.ProCGroups.Abelian.MetabelianPeripheralGenerators
public import Nyll.ProCGroups.FreeProC.FreeMetabelianFromAbelianCoverCharacters
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisOuterRigidity
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPGeneratorLine
public import Nyll.ProCGroups.Topologies.OpenMatrixCentralizer
public import Nyll.GaloisCohomology.FieldTheory.NormalArithmeticSubalgebra
public import StacksFrontier.RingTheory.Smooth.RegularRing
public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.PuncturedGenusZeroIsom
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelScalarRigidity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.SplitRationalModelConstantComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.OpenOuterGaloisAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.OuterCentralizerRestriction
public import Nyll.ProCGroups.FreeProC.MetabelianClosedSubgroupAction
public import Nyll.ProCGroups.FreeProC.FreeMetabelianOuterTopology
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.FreeMetabelianSlimnessAcrossUniverses

/-!
# Metabelian geometry of hyperbolic curves I

The numbering follows [Naganori Yamaguchi, arXiv:2612.06709v1](https://arxiv.org/abs/2612.06709v1).
Theorems 4.1 and 6.3 are Theorems A and B in the introduction. Some entries
use several declarations and describe how their conclusions fit together.

## 1. Geometric and arithmetic quotients

* **Lemma 1.1.**
  `ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet.exactSequence`,
  `ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet.abelianProSigmaImageEquiv`
  and its equivariance.
* **Proposition 1.2.** `AnabelianGeometry.tame_curve_twoPrimeSet_torsionFree_centerFree`.
* **Proposition 1.3.** `primaryGeometricEquivOfMarked_conjugation` compares the
  base primary geometric groups. `coverGeometricPrimaryEquiv_naturality`
  compares endomorphisms of the retained geometric cover groups, and
  `abelianFirstIntermediatePrimaryEquivOfMarked_cover_conjugation` gives the deck action.
  Apply `coverGeometricPrimaryMap_injective` on the original geometric open
  preimage, then `preimageCoverArithmeticPrimaryEquiv` on the arithmetic preimage.
  Its representative and label formulas are `preimageCoverArithmeticPrimaryEquiv_apply_mk`
  and `preimageCoverArithmeticPrimaryEquiv_over`.
  `mixedBaseArithmeticPrimaryEquiv` identifies the bottom quotients.
  Compose the two instances of `preimageCoverArithmeticPrimaryEquiv_coverToBase`
  with `arithmeticPrimaryCongrOfMarkedOpenCover_coverToBase` for the marked square.
  Use `arithmeticPrimaryCongrOfMarkedOpenCover_inclusion` together with
  `preimageCoverArithmeticPrimaryEquiv_inclusion` for nested covers.
  `arithmeticPrimaryGeometricKernelEquiv` identifies the geometric kernels.
  For a prime different from the characteristic, apply
  `nativeTameCoverArithmeticPrimaryEquiv` and `arithmeticPrimaryEquivOfEtaleTame`
  to compare at the actual cover points. The comparison of arithmetic
  conjugation on the geometric groups is
  `arithmeticPrimaryGeometricCongr_conjugation`.
  At the characteristic prime, obtain the native geometric data from
  `exists_nativeTameCoverCharacteristicPrimaryData` on the pointed range
  and compactification square. Use
  `exists_tameCharacteristicPrimaryCompactificationEquiv_at` to identify
  the other geometric primary group with the same proper quotient.
  `exists_arithmeticPrimaryEquiv_of_matchedGeometricModels` compares the
  original pointed representatives and preserves their arithmetic labels.
  `markedOpenCoverDeckEquiv_apply_mk` identifies the two deck quotients on
  their representatives, and
  `markedOpenCoverGeometricEquiv_primaryConjugation` gives equivariance for
  the corresponding deck actions.
  `tameMarked_hyperbolic_iff_and_type` recovers the type of the base curves.
  For the covering curves, `arithmeticPrimaryGeometricCongr_exists_lift` and
  `matchedCoverPrimaryEquiv_equivariant` give an equivariant primary
  comparison over the common Galois labels. Apply
  `equivariantPrimary_compactificationKernel_of_finite_extension` with the
  identity extension and
  `primary_geometricGenus_and_truncatedBoundary_of_mapped_kernel`.
  `finiteSurjective_proper_iff` transfers properness to each finite cover,
  and `geometricBoundary_card_eq_of_truncated_of_proper_iff` recovers the
  cusp count from the truncated count.

## 2. Finite fields

* **Definition 2.1 and the Frobenius fibre before Lemma 2.5.**
  `AnabelianGeometry.FiniteField.ArithmeticSection.geometricConjugacySetoid` and
  `AnabelianGeometry.FiniteField.ArithmeticSection.geometricSectionAbelianizedFrobeniusEquiv`.
  `rationalPointSectionClass` defines the point map independently of the fibre comparison.
  `rationalPointSectionClassEquiv_of_boundaryDegree` gives the bijection to its image
  when the total boundary degree exceeds one.
  `ArithmeticSection.rationalPointSectionClass_injective_of_genus_pos` and
  `ArithmeticSection.rationalPointSectionClassEquiv_of_genus_pos` give the
  point-class injection and bijection in positive genus, including proper curves.
  `ArithmeticSection.rationalPointSectionClass_injective_of_hyperbolic` and
  `ArithmeticSection.rationalPointSectionClassEquiv_of_hyperbolic` give the
  point-class injection and bijection for every hyperbolic type.
* **Remark 2.2.** `ArithmeticSection.restrictGeometricSectionClasses` and
  `ArithmeticSection.geometricSectionArithmeticAction` give restriction and the action
  of the arithmetic quotient on the geometric conjugacy classes.
  `restrictGeometricSectionClasses_conjugate` gives compatibility with restriction.
  `originalConstantCoverPointSectionClass` compares the native point class with
  its class over the corresponding open subgroup. It uses
  `constantCoverTameFirstQuotientEquiv_arithmetic` to preserve the arithmetic
  labels and `geometricSectionClassesReparametrizationEquiv` to change their domain.
  To check restriction, apply `constantCoverRationalPointOfOriginal_inclusion`
  and `exists_repointedFieldPointGaloisHom_pushforward_restrictScalars` to the
  map of the two native constant covers. The latter chooses a lower-stage
  fibre comparison compatible with any choice upstairs.
  `fixingSubgroupContinuousEquiv_restrictScalars` identifies the arithmetic labels,
  and `nativeConstantCoverGroup_inclusion` makes the two values equal in the
  original étale group. Apply `originalConstantCoverPointSection_apply` to
  compare their first-quotient values, and `originalConstantCoverPointSectionClass_eq`
  to pass to classes independently of the fibre choices.
  For the arithmetic action, take a lift labelled by the inverse of the arithmetic
  automorphism in `exists_constantCoverPointGaloisHom_coefficient`. With the inverse
  precomposition convention in `originalPointCoefficientMap`, this acts on the
  point by the given automorphism. `constantCoverRationalPointOfOriginal_coefficient`
  identifies the moved point on the native cover. Evaluate the two representatives
  using `originalConstantCoverPointSection_apply`, then descend conjugation using
  `geometricSectionArithmeticAction_apply_lift`.
  `originalPointCoefficientMap_comp_intermediateFieldPointMap` compares this
  point action before and after scalar extension.
* **Lemma 2.3.** `ArithmeticSection.isInteriorGeometric_iff_openNeighborhood_rationalPoints`.
* **Proposition 2.4.** `isGeometric_transport_iff_of_markedSigma_openSubgroup` gives
  preservation over open constant subgroups.
  `AnabelianGeometry.FiniteField.nonempty_markedProperTameFirstCover_points_iff`
  compares rational point existence on the actual corresponding covers of proper curves.
  `AnabelianGeometry.FiniteField.exists_markedProperTame_rationalPoint_section`
  transports their rational-point sections in full tame abelianization.
  `existsUnique_markedProperRayRationalPointEquiv_of_fiberIso` gives the unique
  Frobenius-preserving point bijection for proper positive-genus curves.
  `existsUnique_constantCoverProperRayRationalPointEquiv` computes the bijection
  on each actual constant cover using the native marked Ray class map.
  `originalMarkedOpenPointFrobenius_compatible` proves compatibility with extension
  of the coefficient field, and `exists_originalMarkedProperPointCorrespondence`
  constructs the resulting bijection of geometric points for proper curves.
  For every hyperbolic type, choose the finite-stage bijections supplied by
  `exists_originalMarkedHyperbolicOpenPointStage` and apply
  `existsUnique_originalMarkedOpenPointEquiv_of_frobeniusStages` with the bottom
  intermediate field. This gives the unique geometric-point bijection extending
  the Frobenius-preserving maps.
  `originalMarkedOpenPointFrobeniusAtStage_coefficient` gives the finite-stage
  Galois equivariance, using `constantCoverRayRationalPointEquiv_coefficient_of_frobenius`.
  Apply `originalOpenPointEquiv_coefficient` to the resulting geometric-point bijection.
  To identify the transported point class at each finite stage, use
  `rationalPointSectionClass_eq` with a chosen fibre comparison on each curve.
  `constantCoverRationalPointFirstSection_frobenius` evaluates those representatives
  in native Ray coordinates. Apply `constantCoverRayEquivOfMarked_tameAbelian`
  and the finite-stage Frobenius matching to get the hypothesis of
  `geometricSectionClassesTransportEquiv_of_markedFrobenius`.
  `constantCoverMarkedTameEquiv_first` identifies this class transport with
  the restriction of the original first-quotient comparison.
  `geometricSectionClassesTransportEquiv_restrict` and
  `geometricSectionClassesTransportEquiv_arithmeticAction` give its naturality.
  `exists_unique_firstCoverInteriorEquiv_of_markedSigma` recovers the geometric
  interior points equivariantly in the marked cover setting.
* **Lemma 2.5.** `tameAbelianDegree_surjective` and `tameDegreeZeroDivisorArtinEquiv`
  give the exact row in degree-zero modulus divisor class coordinates.
  `tameDegreeZeroDivisorArtinEquiv_abel` gives the Frobenius difference formula.
  `AlgebraicCurve.CurveModel.rigidifiedZeroClassEquiv` identifies the divisor classes
  with Euler degree-zero rigidified line-bundle classes over the original field.
  `AlgebraicCurve.CurveModel.divisorClassPicardZeroEquiv` identifies these with
  the geometric-fibre Picard-zero subgroup before sheafification.
  `modulusPicardZero_toSheafify_field_injective` embeds this subgroup into the
  ground-field sections of the fppf Picard-zero sheaf.
  `modulusPicardZero_exists_finiteExtension_representative` gives line-bundle
  representatives after a finite extension.
  `modulusPicardZero_toSheafify_field_surjective_of_ordinary` reduces
  ground-field lifting to the ordinary Picard-zero sheaf, including at empty modulus.
  `ordinaryPicardZero_toSheafify_field_surjective_of_finite_constants` establishes
  ordinary lifting by taking norms and using a divisor of degree one.
  `AlgebraicCurve.CurveModel.divisorClassPointEquivOfFiniteConstants` identifies
  degree-zero divisor classes with the finite-field points of the generalized Jacobian.
  `AlgebraicCurve.CurveModel.divisorClassPoint_constantPullback` identifies
  conorm of a degree-zero divisor with the actual scalar extension of its generalized
  Jacobian point, using the whole pulled-back modulus.
  `AlgebraicCurve.CurveModel.functionFieldModulus_apply_of_constantPullback` compares
  its Cartier multiplicities place by place.
  `constantCoverCompactificationFieldCoordinate_algebraMap` identifies the field
  extension used in this scalar comparison with that of the original constant cover.
  `constantCoverCartierBoundary_scalarExtension` identifies the whole scalar-extended
  Cartier modulus with the boundary of the larger cover.
  `constantCoverCartierPoint_scalarExtension_onDivisor` computes scalar extension
  of the point using the conorm on the original dense open of the constant cover.
  `constantCoverJacobianPointArtin_transfer` proves the square on all rational points
  in the native ray coordinates of those covers.
  `constantCoverJacobianPointTameArtin_transfer` identifies this square on the
  original tame abelianizations.
  `exists_relativeDivisor_of_tameBoundary` identifies the Cartier modulus with the
  reduced tame boundary. `tameGeneralizedJacobianArtin_exact` gives the exact row
  with the generalized Jacobian points and the original arithmetic degree map.
  `AlgebraicCurve.CurveModel.jacobianPointRayArtinEquiv` gives the matching map
  in native ray coordinates for any Cartier presentation of the boundary.
  `AlgebraicCurve.CurveModel.jacobianPointRayArtinEquiv_classAbel` gives the
  Frobenius difference for the point represented by an Abel divisor.
  `FunctionField.RayClass.divisorClassBaseChange_mk` and
  `FunctionField.RayClass.divisorClassBaseChange_artin` identify transfer with
  pullback of modulus divisor classes.
  `FunctionField.RayClass.divisorAwayArtin_pullbackConstants` gives the conorm formula
  for the native arithmetic ray quotients over the larger coefficient field.
  `constantCoverRayTransfer_divisorAway` specializes it to the actual nested constant covers.
  `FunctionField.RayClass.divisorClassZeroArtinEquiv_mkZero` identifies its restriction
  to degree-zero divisors with the degree-zero Artin equivalence.
  `constantCoverRayTransfer_degree_and_injective` gives normalized-degree
  compatibility. `constantCoverTameTransfer_injective` gives injectivity on the
  actual tame abelianizations, including at empty modulus.
  `constantCoverRayTransfer_artin`,
  `constantCoverRayTransfer_arithmeticFrobenius`, and
  `constantStageReconstructedRestrictedRayEquiv_transfer_artin` give transfer for
  the actual ray-class maps and the indicated constant stages.
  `ArithmeticSection.transfer_section_frobenius` gives the restriction formula
  on abelianized Frobenius evaluations of arbitrary sections.
* **Proposition 2.6, the finite-stage diagram.**
  `constantCoverJacobianEquivOfMarked` constructs the marked isomorphism on
  the Jacobian's rational points, and `constantCoverJacobianEquivOfMarked_artin`
  computes it in the original Artin coordinates.
  `constantCoverJacobianEquivOfMarked_abel` proves the Abel–Jacobi diagram at every
  finite stage for the point correspondence preserving marked Frobenius values.
  `constantCoverCompactificationFieldCoordinate_iso` compares the native compactification
  with the iterated scalar extension in the prescribed generic coordinate.
  `AlgebraicCurve.CurveModel.exists_modulusIso_curveIso_of_modulus` identifies their full
  boundary schemes, and `AlgebraicCurve.CurveModel.divisorClassPoint_curveIso_mkZero`
  transports the divisor-class points under the induced Jacobian isomorphism.
  `constantCoverJacobianPointArtin_nativeTransfer` proves the transfer formula
  with arbitrary Cartier presentations of both actual finite stages.
  `constantCoverJacobianPointTransfer_eq_scalarExtension` identifies the Artin-defined
  point homomorphism with the geometric transition, and
  `constantCoverJacobianEquivOfMarked_transfer` proves the finite-stage square.
  `constantCoverCartierBoundary_eq_comap` identifies the finite-stage boundary
  ideal with the pullback of the original one, including multiplicities.
  `constantCoverCartierBoundary_exists_modulusIso` identifies their full Cartier
  subschemes, and `constantCoverOriginalJacobianPointEquiv` compares the native
  point group with the points of the original Jacobian over that field.
  `constantCoverOriginalJacobianPointEquiv_raw` gives this comparison on a
  rigidified class, and `pointEquiv_of_raw_comp` identifies restriction on such
  representatives with the original group scheme’s point restriction.
  `originalCoefficientZeroClass_tower` identifies the two restrictions of the
  rigidified coefficient class, and `constantCoverJacobianPointTransfer_original`
  identifies the native transfer with restriction of the original Jacobian point.
  `constantCoverRayEquivOfMarked_degree` proves degree preservation on the
  original constant covers. `constantCoverRayDegreeZeroEquivOfMarked`
  restricts the same marked ray map to degree zero.
  `AlgebraicCurve.CurveModel.divisorClassPoint_abel` identifies the point of the
  full-modulus Abel divisor with the actual scheme Abel–Jacobi value.
  `AlgebraicCurve.CurveModel.jacobianPointRayArtinEquiv_modulusAbelMap` computes its
  Artin value as the difference of the two original rational-place Frobenius elements.
  `tameBoundaryJacobianRayEquiv_abel` expresses it directly in terms of the
  rational-point Frobenius on the original open curve.
  `exists_jacobianPoint_finiteIntermediateField` gives an actual finite field of
  definition for every geometric Jacobian point, and
  `intermediateFieldPointMap_comp_injective` identifies a point by its scalar extension.
  `existsUnique_jacobianPointEquiv_of_compatibleStages` glues compatible
  isomorphisms of the original Jacobians’ points over finite subextensions.
  `originalJacobianBoundaryStage` supplies the native Cartier presentations and their
  comparisons with the original modulus. `originalMarkedJacobianEquiv_atStage` and
  `originalMarkedJacobianEquiv_atStage_transfer` construct the original finite-stage
  point isomorphisms and prove their compatibility.
  `existsUnique_originalMarkedGeometricJacobianEquiv` gives the unique isomorphism
  over the algebraic closure that restricts to these marked maps.
  `tameBoundaryComplement_range` identifies the original open curve with the complement
  of the Cartier boundary. `modulusAbelDifferencePoint_eq_modulusAbelMap` identifies the
  canonically rigidified difference with the scheme Abel map on rational points.
  `modulusAbelDifferencePoint_comp` and `originalCoefficientZeroClass_abelDifference`
  prove restriction of this difference on test schemes and coefficient comparisons.
  `constantCoverOriginalJacobianPointEquiv_abelDifference` identifies the actual native
  Abel value with the same point difference on the original Jacobian over that field.
  `originalMarkedJacobianEquiv_atStage_abel` proves the Abel diagram on the original
  Jacobian points over each finite field, with the marked Frobenius correspondence.
  `exists_finiteIntermediateField_point_pair` descends the point and the Abel basepoint to a
  common finite field. `existsUnique_originalMarkedGeometricJacobianEquiv_abel` gives the
  diagram over the algebraic closure for the point correspondence with the finite
  restrictions of Proposition 2.4, expressed by `originalMarkedPointCorrespondenceAtStage`.
  `existsUnique_originalMarkedGeometricJacobianEquiv_abel_of_cofinal` uses these restrictions
  over fields containing a fixed finite extension, such as a boundary-splitting field.
  `constantCoverRationalGeometricPlaceLift_point` identifies the geometric lift of a
  rational place with the center of the actual scalar extension of its scheme point.
  `exists_nativeRationalPointEquiv_of_geometricSemilocalStage` extracts the actual rational
  point equivalence and its Frobenius formula on each boundary-splitting stage.
  `existsUnique_openPointEquiv_of_cofinalPlaces` glues cofinal point maps with matching
  geometric place coordinates.
  `exists_originalMarkedPointCorrespondence_of_cofinalPlaces` passes these point maps
  to the original open curves and supplies the Frobenius comparison in the Abel diagram.
  `exists_originalMarkedGeometricJacobianEquiv_abel_of_hyperbolic` assembles the
  Frobenius correspondences over all finite fields of definition and compares
  Abel differences. This includes proper hyperbolic curves and does not require
  a lower bound on the number of cusps.
* **Theorem 2.7, including proper curves.**
  For hyperbolic curves of type other than `(1,1)`,
  `finiteField_tame_mixed_hyperbolic_reconstruction` and
  `finiteField_etaleMixed_hyperbolic_reconstruction` give a semilinear
  isomorphism inducing the specified geometric abelian action. On the
  arithmetic first quotient one geometric conjugation suffices.
  `finiteField_etaleMetabelian_hyperbolic_field_realization` includes the
  function field and closed points for the full metabelian quotient.
  The independent geometric statement
  `finiteField_semilinear_of_frobenius_abelImage` realizes a pointed
  Frobenius-equivariant Abel image comparison in every characteristic.
* **Theorem 2.7 with at least three geometric cusps.**
  `AnabelianGeometry.FiniteField.finiteField_mixed_reconstruction` realizes the
  geometric abelian and arithmetic first-quotient actions by a semilinear curve isomorphism.
* **Remark 2.8.** `exists_markedFieldEquiv_with_constantStages` uses the
  multiplicative-group reconstruction in the case of at least three geometric cusps.

## 3. Specialization

* **Lemma 3.1.** `exists_ordinaryDVRCompletedCoefficients` supplies the
  coefficient maps and inertia comparison for the given henselian DVR.
  `completedStrictMarkedModel_geometry` and `completedClosedCurveChart_geometry`
  construct the smooth proper model with split boundary and its closed chart.
  Use `exists_originalCompletedGenericCharts` and
  `exists_geometricAbelianEquiv_of_compatibleCoefficientExtensions` for the
  equivariant generic comparison, and
  `exists_originalCompletedClosedTameAbelianComparison` for the original
  closed tame abelianization.

  For a nonempty boundary in positive residue characteristic, use
  `exists_completedDVR_abelianSpecialization_of_literal_closed_fibre` to
  construct the full abelian specialization with pro-residue-primary kernel.
  In the proper case, `exists_properCompleted_relativeAbelianLift` and
  `exists_properRelativeTameLifts_of_abelianLift` give the matched relative
  lifts. `properSpecializationPath_representative` identifies the same
  specialization with the one in
  `properComplete_geometricSpecialization_proP_abelianKernel`.
  `exists_finiteEtale_auxiliaryMark_of_smoothProper` furnishes a Jacobian mark
  in either case. Apply `completedPrimaryKernel_iff_inertiaProjection_of_sections`
  for the residue prime. The closed target is torsion-free by
  `tame_abelianProP_padic_isTorsionFree_at_point`.

  Away from the residue prime,
  `primaryQuotientMap_bijective_of_surjective_proP_ker` gives bijectivity and
  `exists_primarySpecializationCoinvariantEquiv_of_arithmeticFactorization`
  identifies the torsion-free inertia coinvariants using the factorization in
  `exists_arithmeticFactorization_of_relativeAbelianLift`. Use
  `primarySpecializationKernel_iff_of_coinvariantEquiv` to express this as a
  representative kernel. In residue characteristic zero,
  `exists_completedDVR_fullTameAbelianSpecialization_residueCharZero` and
  `properComplete_geometricSpecialization_residueCharZero_bijective` give
  the starting bijectivity for open and proper models, respectively.
  `exists_originalAbelianSpecialization_of_coefficientComparisons` transports
  the coinvariant comparison. Use
  `abelianSpecialization_ker_eq_bot_of_primaryComparison` for the trivial
  total kernel in residue characteristic zero.

* **Proposition 3.2.** `exists_originalProperMixedSpecialization_finiteCriterion`
  and `exists_ordinaryDVRMarkedOpenMixedSpecialization` give the surjective
  specialization and finite quotient criterion on the original fibres of
  proper and punctured models, respectively. Apply
  `ker_eq_sInf_of_finiteSpecializationFactorCriterion` for the intersection
  formula and `finiteSpecializationFactorCriterion_on_originalAbelianization`
  for the criterion on the full abelian group.

  On the common completed open chart,
  `exists_completedDVR_mixedAndAbelianSpecialization_of_literal_closed_fibre` uses the
  same relative lifts as Lemma 3.1 in positive residue characteristic.
  In residue characteristic zero,
  `markedOpen_mixedSpecializationOfBijectiveClosedFibre_finiteCriterion` gives
  the bijective mixed comparison and
  `mixedSpecializationOfBijectiveClosedFibre_abelianization` gives its
  abelianization. Use `openSpecialization_transport_mixedAndAbelian_of_abelianSquare`
  to transport both maps along the same geometric fibre comparisons.

* **Corollary 3.3.** `SchemeTheory.exists_regularPrimeChain` constructs the
  regular chain with characteristic-zero fraction fields before its closed
  point. `RegularPrimeChain.stepLocalization_isDiscreteValuationRing`,
  `RegularPrimeChain.stepFractionFieldEquiv`, and
  `RegularPrimeChain.stepResidueFieldEquiv` give the DVR and coefficient fields
  of each adjacent step. `ordinaryHenselization_isDiscreteValuationRing`
  supplies the actual henselian DVR. Identify its fraction-field Galois group
  with the original decomposition group using
  `normalizationDecompositionOrdinaryFractionEquiv` and the actual arithmetic
  preimage using `exists_arithmeticScalarPreimageEquiv`. Restrict the
  comparisons with `OverQuotientEquiv.restrictPreimage`; the mixed quotient
  commutes with this restriction by `geometricQuotientPreimageEquiv`.

  `exists_ordinaryDVRCompletedCoefficientActions` fixes the completed model
  and gives compatible lifts for every label, with a surjection to the
  original residue Galois group. On a proper model use
  `exists_fixed_properSpecializationCoefficientData`,
  `exists_properGenericMixedCoordinates`, and
  `exists_properSpecializationLiftFamily_of_fixedCoefficientSquares`.
  On the open model, `exists_fixed_completedMarkedPairActions` gives the
  simultaneous coefficient actions, and
  `exists_completedClosedTameKernel_of_markedResidueSquare` identifies the
  closed tame group with the residue arithmetic kernel. In positive residue
  characteristic apply `nonempty_markedOpenArithmeticLift_of_nativeSpecialization`
  to the relative maps in Lemma 3.1 and Proposition 3.2. The same abelian map
  is compared with the characteristic-primary inertia kernel using
  `exists_repointedRelativeAbelianSpecialization_of_genericChart` and
  `primarySpecialization_eq_one_iff_of_pointComparisons`.
  `transportedAbelianSpecialization_eq_of_repointing` identifies the
  resulting abelian map on the original fibres. In residue characteristic zero,
  `exists_markedOpenSpecializationLiftFamily_residueCharZero` gives the lifts
  for the same bijective specialization. The equality in
  `mixedSpecializationOfBijectiveClosedFibre_eq_postcomp` identifies its
  pointed comparison from Proposition 3.2.
  Apply the coefficient action of each inverse label to obtain the arithmetic
  lift with the original label.
  `exists_markedGenericMixedAndAbelianComparison` gives the generic comparison
  and the pointed action along the chosen coefficient projection.
  `intertwinesSpecializationLifts_of_completedMarkedCoefficientActions`
  transports these lifts to the original arithmetic kernels.

  `exists_geometricMixedSpecialization_of_marked_inertia` compares the two
  geometric mixed specializations in positive residue characteristic. In
  residue characteristic zero use
  `exists_geometricSpecializationEquivs_of_bijective_mixed`. Transport the
  geometric square by `geometricSpecializationSquare_of_kernelCoordinates`
  and extend it by `existsUnique_arithmeticSpecialization_of_geometricSquare`,
  using the center-free geometric groups of Proposition 1.2.
  `exists_arithmeticSpecializations_along_chain` iterates these squares.
  `IsArithmeticSpecialization.trans`, `IsArithmeticSpecialization.along`, and
  `arithmeticSpecializations_along_chain_geometricInnerRelated` give the
  composition and geometric conjugation statements.
  `IsArithmeticSpecialization.abelianization` gives the abelian square. Use
  `geometricAbelianSpecialization_bijective_modPower` at each step to compare
  the abelianizations modulo a positive integer invertible on the original base.

## 4. Characteristic zero

* **Theorem A (Theorem 4.1), including proper curves.**
  `finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure` gives
  the unique realization of the geometric abelian action over a field
  finitely generated over `ℚ`. It requires hyperbolicity of the source
  and excludes type `(1,1)`. The boundary may be empty.
  `finitelyGeneratedMetabelianCurveReconstruction` treats the full
  metabelian quotient. The number field specializations are
  `numberFieldMixedHyperbolicReconstruction` and
  `numberFieldMetabelianCurveReconstruction`.
* **Theorem A (Theorem 4.1) with at least three geometric cusps.**
  `finitelyGeneratedMixedCurveReconstruction_of_isSepClosure`
  gives the unique realization of the full geometric abelian action over a
  field finitely generated over `ℚ`.
  `exists_abelianComparisonModulus`, `openCurveIso_eq_of_fullAbelianAction_eq_of_affineHyperbolic`,
  and `exists_principalOpen_fiber_bijective_of_finite_unramified` are the comparison modulus,
  affine uniqueness, and finite unramified spreading steps in the proof.
  `exists_maximalIdeal_primeResidue_of_finiteType_int` gives the prime-field
  closed point for a finitely generated integral model.
  `exists_common_coefficient_ring_of_split_sections` constructs
  the common split marked models with the comparison integer invertible for
  any characteristic-zero finitely generated base. Enlarge the coefficient ring
  with `Subalgebra.exists_le_normal_int_model_of_fg` and select the prime-field
  closed point on the resulting smooth ring. `Algebra.isRegularRing_of_smooth`
  gives regularity of the local model at that point.
  `PadicInt.exists_algebraicIndependent_lifts` supplies generic coordinates
  with the prescribed values in the prime residue field. Apply
  `PadicInt.exists_injective_padicLift_of_smooth` to the smooth model and
  `exists_primeResidueValuation_of_finiteType_model` to its fraction field.
  `exists_primeValuation_geometricIso_modPower` uses the completed Frobenius
  comparisons and the chosen marked residue models.
  `exists_finitelyGenerated_geometricIso_modPower_of_mixed` gives the
  isomorphism of the original geometric curves with the prescribed action
  modulo the comparison power. The realization theorem descends that
  isomorphism and recovers the full abelian action.
* **Proposition 4.2, all hyperbolic types.**
  `finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic`
  realizes the geometric abelian action uniquely. In type `(1,1)` the
  proof derives affineness on both sides and uses the covering argument.
  For every other type it passes to the mixed quotient and applies Theorem A.
  `finitelyGeneratedEtaleThreeStepOpenCurveIsomEquiv_of_hyperbolic` and
  `finitelyGeneratedTameThreeStepOpenCurveIsomEquiv_of_hyperbolic`
  identify curve isomorphisms with the image of the corresponding action
  of outer isomorphisms. Over a finite field the separate theorem
  `finiteField_threeStep_smooth_scheme_isomorphism` gives existence
  of a scheme isomorphism for every hyperbolic type.
* **Proposition 4.2, affine case.**
  `finitelyGeneratedTameThreeStepAffineCurveReconstruction` realizes the full
  geometric abelian action over a field finitely generated over `ℚ`.
  For one or two geometric cusps, `exists_threeStep_sourceGrowthCover_of_charZero`
  constructs the cover with at least three geometric cusps. Apply
  `finitelyGeneratedThreeStepReconstruction_of_threeBoundary` on that cover and
  use `exists_finitelyGeneratedIso_of_threeStep_matchedNormalCovers` to descend
  to the original curves. `finitelyGeneratedTameThreeStepAffineCurveIsomEquiv`
  gives the resulting equivalence with scheme isomorphisms.
* **Remark 4.3, the once-punctured elliptic curve comparison.**
  `Zsqrtd.negFive_two_ideal_not_homothetic` distinguishes the two complex
  lattices. `Zsqrtd.exists_negFiveComplexLattice_degreeTwo` and
  `Zsqrtd.exists_negFiveComplexLattice_degreeThree` compute the kernel orders
  of the two complex torus maps.

  `exists_discriminantMinusTwentyIsogenyNumberField` supplies a common number
  field for the explicit algebraic models and maps.
  `exists_discriminantMinusTwentyTwoModelMap` and
  `exists_discriminantMinusTwentyThreeModelMap` construct the finite flat maps
  of degrees two and three on the proper models.
  `map_affineChart_complement_section` identifies the images of the rational
  points at infinity using the horizontal pole orders.
  `geometricGenus_compactification_eq_one` computes the genus of each
  compactification, and `finiteFlat_etale_of_geometricGenus_eq_one` proves
  étaleness. `discriminantMinusTwenty_affineBaseChange_not_iso` distinguishes
  the two punctured curves over an algebraic closure.
  `exists_discriminantMinusTwenty_geometricAbelianEquiv`
  uses both proper maps to compare the actual geometric abelianizations and
  their Galois actions on the punctured curves.

  `range_coefficientPullbackOpen_eq_compl_section` and
  `geometricGenus_eq_genusFF_coefficientPullbackOpen` describe the actual
  coefficient pullback. `exists_profiniteIntegerProductEquiv_genusOneAbelianization` computes the
  two profinite abelian coordinates. `singlePuncture_closedCommutator_eq_cuspNormalClosure`
  identifies the geometric closed commutator with the closed normal subgroup
  generated by the chosen cusp inertia.
  `natCard_primePowerCharacters_oneBoundary_fullMetabelian` computes the
  cyclic character counts on open normal subgroups with abelian quotient.
  `natCard_hom_openSubgroup_freeProfinite` gives the free group's corresponding
  Schreier formula, and
  `exists_continuousMulEquiv_freeMetabelian_of_abelianCoverCharacters` uses the
  comparison to identify the metabelian quotient of a free source once a
  surjection with the prescribed abelianization is given.
  `exists_generatingPair_of_abelianPair_and_peripheral` constructs a generating
  pair whose commutator generates the prescribed closed cyclic subgroup.
  `closedPointStalkInertia_eq_topologicalClosure_zpowers_of_charZero` makes
  this construction applicable to the original normalization inertia image.
  `exists_singlePuncture_metabelianPeripheralMarking` combines the group and
  cover comparisons to mark the actual geometric metabelian quotient.

  `exists_freeProfinite_metabelianPeripheralLift_of_abelianEquiv` lifts an
  abelian isomorphism preserving the commutator subgroup marking, and
  `exists_conjugation_of_rankTwoMaxSolvPeripheralIA` identifies the
  peripheral-preserving automorphisms acting trivially on the abelianization
  as inner. `fullMetabelianPeripheralImage_of_pointedOriginalInertiaImage`
  transports equality of the chosen inertia images into the full metabelian
  arithmetic kernel. `nativeRationalCuspMetabelianSubgroup_eq_transport` and
  `nativeRationalCuspMetabelianSubgroup_normalizingLift` identify the resulting
  subgroup and give representatives normalizing it over every Galois label.
  Combine `exists_discriminantMinusTwenty_geometricAbelianEquiv` with
  `exists_arithmeticMetabelianEquiv_of_geometricAbelianEquiv` to extend the
  abelian comparison once those peripheral markings are aligned.

## 5. Cuspidal inertia

* **Lemma 5.1.** `abelianCoverTests_iff_unique_cuspNormalGenerator`.
* **Lemma 5.2.** `exists_fixed_cusp_iff_exists_invariantCuspCoefficients` and
  `eq_single_of_unique_finite_cuspOrbit`.
* **Definition 5.3.** `AnabelianGeometry.CuspidalInertia.IsNormallyTerminal` and
  `AnabelianGeometry.CuspidalInertia.IsCyclotomicType`.
* **Proposition 5.4.** `original_metabelian_cusp_iff_cyclotomic_and_normallyTerminal`.
* **Corollary 5.5.** `metabelian_marked_cuspOuterCorrespondence`,
  `metabelian_marked_existsUnique_geometricBoundaryEquiv`, and
  `metabelian_marked_exists_coverCuspAction`.

## 6. Genus zero

* **Lemma 6.1.** `metabelianAbelianProjection_injOn_generatorLine` detects the
  actual generator line in the abelianization.
  `metabelian_automorphism_generator_eq_padicPower` determines the generator's
  image for a representative preserving that line.
  `actualFreeProPBasis_IA_inner_of_commuting_outer_stabilizer` uses a conjugate
  representative of the scalar class and gives the innerness conclusion.
  `actualFreeProPBasis_outer_eq_of_commuting_and_same_abelian_action` applies
  innerness to the quotient of two representatives to give injectivity.
* **Proposition 6.2.**
  `AnabelianGeometry.WeightFiltration.genusZeroProPMetabelian_geometricAbelianAction_injective`.
* **Theorem B (Theorem 6.3).**
  `AnabelianGeometry.WeightFiltration.genusZeroProPMetabelianIsomEquiv` and
  `AnabelianGeometry.WeightFiltration.genusZeroProPMetabelianIsomEquiv_apply`.
* **Corollary 6.4.** `outer_profinite_freeProPMetabelian` gives the profinite
  topology on the continuous outer automorphism group.
  `continuousOuter_eq_one_of_centralizes_open_freeProPMetabelian_acrossUniverses`
  shows that each open subgroup has trivial centralizer, and
  `center_eq_bot_openSubgroup_freeProPMetabelianOuter_acrossUniverses` gives slimness.
  For the proof, choose the split rational configuration with
  `rationalIntegerPunctures_card` and apply
  `exists_freeProPMetabelianKernel_rationalConfiguration` to identify its
  geometric kernel with the metabelian quotient of the free group.
  `exists_finiteIntermediateField_of_open_outer_action` chooses the finite
  extension whose Galois action lies in the given open subgroup.
  `exists_rationalConfigurationMetabelianConstantPreimage` identifies the
  marked arithmetic group over this extension, and
  `existsUnique_overQuotientEquiv_of_centralizes_open_outer_action` extends the
  centralizing outer class to that arithmetic group.
  Positive powers of lifted transvections lie in the open subgroup by
  `ContinuousAut.exists_pow_mem_of_isOpen`.
  `outerMetabelianAbelianMatrixAction_scalar_of_centralizes_open` gives the
  scalar action. Use
  `metabelianAbelianization_preserves_closed_subgroups_of_centralizes_open`
  and `rationalConfigurationSchemeIso_eq_refl_of_preserves_closed_subgroups`
  to identify the automorphism supplied by Theorem 6.3 with the identity.

## Partial formalizations retained

For the final application of Remark 4.3, choose aligned generic points for the
two curves and identify each original geometric normalization inertia image
with that from the contracted arithmetic normalization prime.
Identifying the algebraic models with the stated complex torus quotients also
remains.
-/
