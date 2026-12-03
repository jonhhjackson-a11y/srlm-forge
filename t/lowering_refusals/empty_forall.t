t 1
task empty_forall(x: int) returns (r: bool)
  ensures r
{
  r := forall i in [0, 0) . r;
}
