import Erdos1020General.StampIssued
import Erdos1020General.StampGridFarSaved
import Erdos1020General.StampGridMiddleSaved
import Erdos1020General.StampGridLargeSaved
import Erdos1020General.StampGridMediumSaved
import Erdos1020General.StampGridSmallSaved
import Erdos1020General.StampFourLowSaved
import Erdos1020General.StampFourFarSaved
import Erdos1020General.StampFourMiddleSaved
import Erdos1020General.StampCornerLargeSaved
import Erdos1020General.StampCornerLowSaved
import Erdos1020General.StampCornerMiddleSaved
import Erdos1020General.StampYMediumSaved
import Erdos1020General.StampFourSmallSaved
import Erdos1020General.StampFourMediumSaved
import Erdos1020General.StampFourLargeSaved
import Erdos1020General.StampYLargeSaved
import Erdos1020General.StampYSmallSaved

/-! These are the declared, ordered tables for sign proofs. This module
loads literal data without requiring the separate row proofs for all
eighteen new layouts. StampIssuedAll proves the table function correct. -/
namespace Erdos1020.Stamp.Atlas
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad

def declared : Layouts
  | .four, .low => Archive.FromFourLow.layout
  | .grid, .low => Archive.Low.layout
  | .corner, .low => Archive.FromCornerLow.layout
  | .four, .middle => Archive.FromFourMiddle.layout
  | .grid, .middle => Archive.FromGridMiddle.layout
  | .corner, .middle => Archive.FromCornerMiddle.layout
  | .four, .far => Archive.FromFourFar.layout
  | .grid, .far => Archive.FromGridFar.layout
  | .four, .small => Archive.FromFourSmall.layout
  | .grid, .small => Archive.FromGridSmall.layout
  | .y, .small => Archive.FromYSmall.layout
  | .corner, .small => Archive.IssuedSmall.layout
  | .four, .medium => Archive.FromFourMedium.layout
  | .grid, .medium => Archive.FromGridMedium.layout
  | .y, .medium => Archive.FromYMedium.layout
  | .corner, .medium => Archive.Medium.layout
  | .four, .large => Archive.FromFourLarge.layout
  | .grid, .large => Archive.FromGridLarge.layout
  | .y, .large => Archive.FromYLarge.layout
  | .corner, .large => Archive.FromCornerLarge.layout
  | _, _ => Archive.Low.layout

end Erdos1020.Stamp.Atlas
