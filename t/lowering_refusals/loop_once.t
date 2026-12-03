t 1
task loop_once(x: int) returns (r: int)
  ensures r == 4
{
  for i in [0, 1) {
    r := 4;
  }
}
