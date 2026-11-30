import TwentySampleFinalReduction
import RatioFamily
import TwentySampleLayout1OrbitFinal
import TwentySampleLayout2OrbitFinal
import TwentySampleLayout3OrbitFinal
import TwentySampleLayout4OrbitFinal
import TwentySampleLayout5OrbitFinal
import TwentySampleLayout6OrbitFinal
import TwentySampleLayout7OrbitFinal
import TwentySampleLayout8OrbitFinal
import TwentySampleLayout9OrbitFinal
import TwentySampleLayout10OrbitFinal
import TwentySampleLayout11OrbitFinal
import TwentySampleLayout12OrbitFinal
import TwentySampleLayout13OrbitFinal
import TwentySampleLayout14OrbitFinal
import TwentySampleLayout15OrbitFinal

namespace CoverForty

/-- No fifteen indexed blocks of capacity twelve cover every pair of forty points. -/
theorem no_fifteen : PublicationSpec.noFifteen :=
  TwentySample.no_fifteen_of_remaining_markings
    TwentySample.CleanOrbit.Layout1.no_layout
    TwentySample.CleanOrbit.Layout2.no_layout
    TwentySample.CleanOrbit.Layout3.no_layout
    TwentySample.CleanOrbit.Layout4.no_layout
    TwentySample.CleanOrbit.Layout5.no_layout
    TwentySample.CleanOrbit.Layout6.no_layout
    TwentySample.CleanOrbit.Layout7.no_layout
    TwentySample.CleanOrbit.Layout8.no_layout
    TwentySample.CleanOrbit.Layout9.no_layout
    TwentySample.CleanOrbit.Layout10.no_layout
    TwentySample.CleanOrbit.Layout11.no_layout
    TwentySample.CleanOrbit.Layout12.no_layout
    TwentySample.CleanOrbit.Layout13.no_layout
    TwentySample.CleanOrbit.Layout14.no_layout
    TwentySample.CleanOrbit.Layout15.no_layout

theorem ratio_four_exact : PublicationSpec.exactCoveringNumber :=
  ratio_four_exact_iff.mpr no_fifteen

theorem ratio_classification : PublicationSpec.familyClassification :=
  fun _ hn => ratio_classification_of_no_fifteen no_fifteen hn

#print axioms no_fifteen
#print axioms ratio_four_exact
#print axioms ratio_classification
end CoverForty
